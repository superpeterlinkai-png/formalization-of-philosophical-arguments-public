# 同一公式与同一句回译的两次判读

[最初的编号回译](NUMBERED_REVIEW.md) · [前次读本评阅](READER_REVIEW.md) · [判词、题面与说明](data/repeated_review.json) · [重建题本](tools/repeated_review.py)

这次判读有两重意思。把中文回译同公式逐一比对时，考察的是它们说的条件、对象和结论能否相互还原。把两份评语放到一起时，考察的是两个会话重读同一对文字时，判断能否重复。例如两次都指出有差异，说明判断相同，这条回译的语义仍值得复核。

24 个分开的同模型 AI 会话各读一组。每项在两组各出现一次。两次指分组次序，实际交卷时间可能不同。题面给公式、中文、定义摘录索引，分章命题另有符号释义。没有提供原段、解读、限制说明、证明正文、其他评分或本题在计划中的用途。一个会话没有同时见到一条的两个版本。题序由编号散列后确定，检查程序按原分组重建每份题本并核对摘要。

公式和回译可以同样漏掉原文的限制。两次判读也会因模型和释义相同，重复同一种误读。要查解释能否成立，仍须沿各条链接回看段落、版本、旁例和所设的前提。

## 同判与异判

| 所读文字 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 编号命题原回译 | 250 | 117（46.8%） | 84 | 8 | 41 | 209/250（83.6%） |
| 同一批命题的修订稿 | 250 | 249（99.6%） | 0 | 0 | 1 | 249/250（99.6%） |
| 《老子》《论语》与宋明三章 | 157 | 152（96.8%） | 1 | 0 | 4 | 153/157（97.5%） |
| 十七章的逐项对读 | 548 | 530（96.7%） | 7 | 0 | 11 | 537/548（98.0%） |
| 改动公式的检验题 | 35 | 0（0.0%） | 35 | 0 | 0 | 35/35（100.0%） |

末列把前面三种同判相加。各行百分数的分母都是该行的项数。检验题把原回译与一处经 Lean 反例检验的改式放在一起。这里看两次都指出差异的有几项。

两次判词的完整分布如下。横线左是第一次，右是第二次。E 表示语义一致，D 表示有实质差异，U 表示凭所给材料难以判定。

| 所读文字 | E-E | E-D | E-U | D-E | D-D | D-U | U-E | U-D | U-U |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 编号命题原回译 | 117 | 2 | 0 | 33 | 84 | 2 | 1 | 3 | 8 |
| 同一批命题的修订稿 | 249 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| 《老子》《论语》与宋明三章 | 152 | 0 | 4 | 0 | 1 | 0 | 0 | 0 | 0 |
| 十七章的逐项对读 | 530 | 5 | 0 | 5 | 7 | 0 | 1 | 0 | 0 |
| 改动公式的检验题 | 0 | 0 | 0 | 0 | 35 | 0 | 0 | 0 | 0 |

## 同一条目的两种回译

在前次评过的 4,737 项里，取其后改过回译的 250 项，包含当时标为有差异或存疑的条目。同一公式配修改前后的两种说法，每种说法各交两组。下表两边都用本轮的判词。这些条目经过选择，不能据此估算全书改动的效果。

| 原稿获判一致的次数 | 修订稿 0 次 | 修订稿 1 次 | 修订稿 2 次 |
| --- | ---: | ---: | ---: |
| 0 次 | 0 | 0 | 97 |
| 1 次 | 0 | 0 | 36 |
| 2 次 | 0 | 1 | 116 |

两种说法都两次获判一致的有 116 项。只有修订稿两次获判一致的有 133 项，只有原稿达到这一点的有 1 项。

## 现行文字

下列分项收录修订稿、中文三章和读本中至少有一次判为有差异或存疑的条目，也列出事后改过回译或符号释义的条目。改式检验题只列未能两次识别出差异的。原判词照录，若回译后来又有调整，在相应条目下并列。旧稿和其他条目的两次评语都保存在题本档案中。

### 同一批命题的修订稿

列出 210 项。在本组全部题目中，回译有 210 项调整，符号释义有 0 项调整。

**[0108](notes/entries/01-KrV.md#0108)**

~~~text
∀(inItself, external, internal, appearance, independent, valid : Prop) . inItself ∨ appearance ⟶ (inItself ⟶ external ∨ internal) ⟶ (external ⟶ ¬independent) ⟶ (inItself ⟶ internal ⟶ ¬valid) ⟶ independent ⟶ valid ⟶ appearance
~~~

所读回译　设对象按自在之物或按现象来考虑。若按自在之物考虑，概念须取自对象或取自主体。取自对象就不独立于经验。若按自在之物考虑而概念取自主体，则仅凭主体所出的概念不能规定对象的性状。在这些假定下，兼有经验独立性与对象效力时就须按现象考虑。

R05-018　一致　自在时取自对象会失去经验独立性，取自主体会失去对象效力，故兼有独立性与效力时只能取现象一项。

R11-020　一致　经验独立性排除取自对象，对象效力排除自在物条件下取自主体，故原析取只余现象。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(inItself, external, internal, appearance, independent, valid : Prop) . inItself ∨ appearance ⟶ (inItself ⟶ external ∨ internal) ⟶ (inItself ⟶ external ⟶ ¬independent) ⟶ (inItself ⟶ internal ⟶ ¬valid) ⟶ independent ⟶ valid ⟶ appearance
~~~

现行回译　设对象按自在之物或按现象来考虑。若按自在之物考虑，概念须取自对象或取自主体。在这一考察下，取自对象就不独立于经验。若按自在之物考虑而概念取自主体，则仅凭主体所出的概念不能规定对象的性状。在这些假定下，兼有经验独立性与对象效力时就须按现象考虑。

**[0125](notes/entries/01-KrV.md#0125)**

~~~text
∀(D : 𝒰) (below : D → D → Prop) (zero : D) . (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ (∀(n : ℕ) (d : D) . below(zero, d) ⟶ Descent(below, zero, d, n))
~~~

所读回译　取一个关系，称为「低于」。若每逢零低于 d，都有 c 使零低于 c 且 c 低于 d，就能从任一这样的 d 起依此关系往下走任意指定的有限步，末项仍高于零。

R01-077　一致　每次均可插入仍高于零的下一项，Descent 递归走满指定步数，在剩余零步时要求末项高于零。

R11-101　一致　每个高于零的起点都有更低而仍高于零的项，足以进行任意给定的有限步下降，零步的起点也合条件。

现行回译　若每个高于零的度和零之间都有一个中间度，就可以从任一正度起往下取任意指定的有限步，末项仍高于零。

**[0165](notes/entries/01-KrV.md#0165)**

~~~text
∃(p, q : ℕ → ℕ) . (∀(x, y : ℕ) . p(x) < p(y) ↔ q(x) < q(y)) ∧ q(1) ∸ q(0) ≠ p(1) ∸ p(0)
~~~

所读回译　有两套以自然数标示的刻度，在所有先后比较上一致。从零号读到一号，各取一号读数减去零号读数，不足减时记零。两套刻度所得的数不同。

R02-019　一致　两刻度对任意两点的严格次序等价，比较的都是一号减零号的自然数截断差。

R07-105　一致　任意两编号读数的严格次序一致，另比较两套一号减零号的自然数截断差，要求结果不同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(S : 𝒰) (present : ℕ → S → Prop) (s : S) (i, j, k : ℕ) . i ≤ j ⟶ j ≤ k ⟶ (∀(t : ℕ) . i ≤ t ⟶ t ≤ j ⟶ present(t, s)) ⟶ (∀(t : ℕ) . j ≤ t ⟶ t ≤ k ⟶ present(t, s)) ⟶ (∀(t : ℕ) . i ≤ t ⟶ t ≤ k ⟶ present(t, s)) ∧ k ∸ i = (j ∸ i) + (k ∸ j)
~~~

现行回译　在自然数刻度上，若同一物在相接的两段时间内都始终实存，它在整个区间也始终实存，且全段时长等于两段时长之和。

**[0188](notes/entries/01-KrV.md#0188)**

~~~text
∀(R, S, W : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ (∀(actual : W) (borrowedChange : Prop) . borrowedChange ⟶ (∃(proof : Ground(actual, Necessary, λ(w : W) . ∀(n : ℕ) . event(u(w), n) ⟶ ObjectiveOrder(k(w), n))) . Independent(proof) ∧ ¬Pure(proof, borrowedChange)))
~~~

所读回译　给定一族情形和相应的图型，每一情形都具备三重综合或统觉的条件。任取其中一项为实际情形。若变易概念取自经验，就有一份论证，结论为凡事件都有客观次序。它的推理根据独立于经验，概念材料却不纯粹。

R04-009　一致　每一情形分别满足三重综合或统觉。任取实际情形且概念借自经验，同一论证独立而不纯。

R11-077　一致　每一情形各自满足三重综合或统觉之一。任取实际情形，在变易概念来自经验时，同一论证独立却不纯粹。

现行回译　沿用上一项的知性、图型和综合条件，取族内任一情形为实际情形。若以外加条件标记变易概念取自经验，就能构造一份给出事件客观次序的论证，其推理根据独立于经验，概念材料却不纯粹。

**[0240](notes/entries/01-KrV.md#0240)**

~~~text
∀(T, K : 𝒰) (before : T → T → Prop) (world : T → Prop) (now : T) . world(now) ⟶ (∀(t : T) . ∃(u : T) . before(u, t)) ⟶ (∀(x, y : T) . x = y ∨ before(x, y) ∨ before(y, x)) ⟶ (∀(slot : T → ℕ) . (∀(x, y : T) . world(x) ⟶ world(y) ⟶ before(x, y) ⟶ slot(x) < slot(y)) ⟶ (∀(conditions : T → K) . (∀(u, t : T) . before(u, t) ⟶ (∀(v : T) . before(v, t) ⟶ ¬world(v)) ⟶ conditions(t) = conditions(u)) ⟶ (∃(t : T) . Begins(before, world, t) ∧ ¬HasGround(conditions, world, t))))
~~~

所读回译　设现在世界存在，时刻可比较且各有更早时刻，世界存在的时刻能按先后严格递增地编入自然数。任给一套条件，只要每逢 t 以前全无世界，t 的条件就和每个早于它的时刻相同，便有一个世界的开端，按这套条件找不到它的充分根据。

R04-002　一致　编号只须在有世界的时刻严格递增。无更早世界时条件相同，开端与无充分根据落在同一时刻。

R08-066　一致　时刻可比且都有前时，世界存在时的编号严格递增。对每套符合条件的赋值，都有一个开端在该赋值下无充分根据。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (scepticalMethod, occasionsConflict, examinesTheObject, aimsToFavourOneParty : X ⟶ Prop) . (∀(x : X) . scepticalMethod(x) ⟶ occasionsConflict(x)) ⟶ (∀(x : X) . scepticalMethod(x) ⟶ examinesTheObject(x)) ⟶ (∀(x : X) . scepticalMethod(x) ⟶ ¬aimsToFavourOneParty(x)) ⟶ ∀(x : X) . scepticalMethod(x) ⟶ occasionsConflict(x) ∧ examinesTheObject(x) ∧ ¬aimsToFavourOneParty(x)
~~~

现行回译　若怀疑的方法引起争执、考察争执的对象，而且目的并非替某一方作有利裁决，则这三项规定落实在同一个程序上。

**[0255](notes/entries/01-KrV.md#0255)**

~~~text
∀(E : 𝒰) (e : E) (law : E → Prop) . law(e) ⟶ (∃(w : Standpoint(E)) . law(appearance(w)) ∧ freedom(w) ∧ necessaryGround(w)) ∧ ¬Settled(SameEvidence[E:=E], freedom) ∧ ¬Settled(SameEvidence[E:=E], necessaryGround)
~~~

所读回译　给定一个守规律的现象，就存在一种立场，其现象守规律，自由与必然根据也都成立。保持现象相同，不能据此单独确定自由，也不能单独确定必然根据。

R02-014　一致　存在立场同时具备三项性质，后两项各自否定同一现象能决定相应性质。

R07-058　一致　一种立场兼有守规律的现象、自由和必然根据，另两项分别否定由现象相同确定自由或必然根据。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(searchForEmpiricalConditions, positsIndependentMember, excludesIntelligibleGroundOfWhole : Prop) . (searchForEmpiricalConditions ⟶ ¬positsIndependentMember) ⟶ searchForEmpiricalConditions ⟶ (¬excludesIntelligibleGroundOfWhole) ⟶ searchForEmpiricalConditions ∧ ¬positsIndependentMember ∧ ¬excludesIntelligibleGroundOfWhole
~~~

现行回译　若经验规则要求继续寻找条件，这一要求排除把系列中的一项立作绝对独立者，而规则又未排除整个系列以理知者为根据，三项限定就同时成立。

**[0283](notes/entries/01-KrV.md#0283)**

~~~text
∀(n : ℕ) . ∃(ask, given : ℕ → ℕ → Prop) . (∀(i, j : ℕ) . given(i, j) ⟶ ask(i, j)) ∧ (∀(k : ℕ) . ∃(x : ℕ) . Steps(ask, 0, k, x)) ∧ Steps(given, 0, n, n) ∧ ¬(∃(x : ℕ) . Steps(given, 0, n + 1, x))
~~~

所读回译　任给自然数 n，可把已给联系都列入可追问的联系。由零号出发，可追问的链能走任意有限步。只沿已给联系从零号走，走 n 步可以到 n 号，走 n 加一步则到不了任何一项。

R05-099　一致　每个 n 可另选两种联系，已给包含于可问，可问能走任意有限步，已给恰能到第 n 步而无下一步。

R12-076　一致　对每个 n 可另选两关系，已给者含于可问者，后者不限步数，前者从零走 n 步到 n 而再无下一步。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(magnitudeDeterminedInRegress, givenBeforeRegress, presupposesGivenInfinity, indefiniteAdvance : Prop) . (magnitudeDeterminedInRegress ⟶ ¬givenBeforeRegress) ⟶ (presupposesGivenInfinity ⟶ givenBeforeRegress) ⟶ magnitudeDeterminedInRegress ⟶ indefiniteAdvance ⟶ indefiniteAdvance ∧ ¬presupposesGivenInfinity
~~~

现行回译　若大小在回溯中才得到规定，预设已给的无限大小又须在此以前已经给出大小，那么在依规则向不定远处推进时，不得预设这样的已给无限。

**[0393](notes/entries/02-KpV.md#0393)**

~~~text
∃(likes, v, w : 𝔹 → 𝔹 → Prop) . likes(true, true) ∧ v(true, true) ∧ ¬Shared(likes, v) ∧ Shared(likes, w) ∧ ¬Universal(w)
~~~

所读回译　两个主体、两种条件的模型里可以有这样的两条规定。指定主体在指定条件下有某种喜好，第一条规定在此有效，却没有覆盖所有具此喜好的主体与条件组合。第二条覆盖全部具此喜好的组合，仍未覆盖一切组合。

R02-091　一致　第一条在指定处有效却未覆盖所有具此喜好的组合，第二条覆盖这些组合但未覆盖一切组合。

R07-022　一致　第一规定在指定的喜好组合有效，另有喜好组合未获覆盖。第二规定覆盖全部喜好组合，仍非普遍有效。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (law, objective, subjective, aPriori : X ⟶ Prop) . (∀(x : X) . law(x) ⟶ objective(x) ∧ subjective(x)) ⟶ (∀(x : X) . law(x) ⟶ aPriori(x)) ⟶ ∀(x : X) . law(x) ⟶ aPriori(x) ∧ objective(x) ∧ subjective(x)
~~~

现行回译　若法则是既客观又主观的自由原则，并且是先天的，则三项规定同时属于这条法则。

**[0397](notes/entries/02-KpV.md#0397)**

~~~text
∀(W, A : 𝒰) (member, indifferent, accept : A → W → Prop) (aids : A → A → W → Prop) (self : A) . (∀(w : W) . member(self, w) ⟶ accept(self, w) ⟶ (∃(a : A) . member(a, w) ∧ aids(a, self, w))) ⟶ (∀(a : A) (w : W) . indifferent(a, w) ⟶ ¬aids(a, self, w)) ⟶ ¬Pass(member, indifferent, accept, self)
~~~

所读回译　若自身作为成员接受某秩序，就须有该秩序中的成员援助自己。若漠然者一概不援助自己，就没有自己身处其中、所有成员都漠然且自己能接受的秩序。

R01-016　一致　援助者与自己在同一秩序中，援助指向自己。Pass 正合成员全漠然、自身在内且接受三项。

R09-074　一致　成员身份与接受都落在自身，同一秩序中的援助者若也漠然便不得援助，因而排除所述秩序的存在。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A, W, C : 𝒰) (member, indifferent : A → W → Prop) (need : W → C → Prop) (canHelp : A → W → C → Prop) (w : W) . (∀(a : A) . member(a,w) ⟶ indifferent(a,w)) ⟶ (∀(a : A) (c : C) . member(a,w) ⟶ indifferent(a,w) ⟶ need(w,c) ⟶ ¬canHelp(a,w,c)) ⟶ ¬(∃(c : C) (a : A) . need(w,c) ∧ member(a,w) ∧ canHelp(a,w,c))
~~~

现行回译　对给定秩序，若所有成员都采取漠然对待他人急难的准则，而持此准则的成员在我有需要的每一场合都不会相助，就没有一个我有需要的场合还能指望某位成员相助。

**[0457](notes/entries/02-KpV.md#0457)**

~~~text
∀(limit : ℕ) . ∃(met : ℕ → ℕ → Prop) . Continuance(progressModel, true) ∧ (∀(k, n : ℕ) . n ≤ limit ⟶ (met(k, n) ↔ k ≤ n)) ∧ (∀(k, n, m : ℕ) . met(k, n) ⟶ n ≤ m ⟶ met(k, m)) ∧ ¬EventuallyAll(met)
~~~

所读回译　任取有限截止点，可让历程一直存续。在第 n 步，只要 n 不超过截止点，达到的要求就恰是编号不大于 n 的各项。在整个历程中，已达到的要求从此总能保留，仍有要求始终达不到。

R03-077　一致　截止点只限于编号规则，保留性贯穿全程，故否定每项终将一直满足，确能推出某一项从未达到。

R08-086　一致　截至指定步数，所达要求恰按编号累积。达到后一直保持，故否定每项终将持续达到就意味着有一项从未达到。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (experiencedImprovement, steadfastResolve, reasonToHope : X ⟶ Prop) . (∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x)) ⟶ (∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x) ⟶ reasonToHope(x)) ⟶ ∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x) ∧ reasonToHope(x)
~~~

现行回译　若经考验的进步使主体认识到坚持的决心，而这些又给他继续进步的希望，则他既认识到这种决心，也有理由怀抱希望。

**[0478](notes/entries/02-KpV.md#0478)**

~~~text
∃(law, gain : 𝔹 → 𝔹) . (∃(x : 𝔹) . Worth(response(law, form, x))) ∧ (∀(x : 𝔹) . ¬Worth(response(gain, matter, x))) ∧ (∀(x : 𝔹) . conforms(response(gain, matter, x))) ∧ ¬(∀(x : 𝔹) . conforms(response(gain, matter, x)) ⟶ conforms(response(law, form, x)))
~~~

所读回译　可以有两套方案。诉诸法则的方案有一次回应具道德价值，也有一次没能合规。诉诸利益的方案每次都合规，却无一次具这种价值。

R05-090　一致　利益方案始终合规却无道德价值，末项遂要求法则方案有一次失规，与后者有道德价值的那次相异。

R10-091　一致　利益方案处处合规而无道德价值，故最后一个蕴涵有反例时，法则方案必有一处不合规。它另有一次具有价值的回应。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (observation, showsReceptivity, provesImprovement : X ⟶ Prop) . (∀(x : X) . observation(x) ⟶ showsReceptivity(x)) ⟶ (∀(x : X) . observation(x) ⟶ ¬provesImprovement(x)) ⟶ (∃(x : X) . observation(x)) ⟶ ∃(x : X) . showsReceptivity(x) ∧ ¬provesImprovement(x)
~~~

现行回译　若这里的观察显示人能感受这种动因，尚未证实道德改善的效果，则有这样的观察时就有感受力的证据，而不能凭它证实改善。

**[0481](notes/entries/02-KpV.md#0481)**

~~~text
∀(i : ℕ) . ∃(a, b : ℕ → Deed) . (∀(n : ℕ) . n < i + 1 ⟶ a(n) = b(n) ∧ HappinessMotive(a(n))) ∧ (∀(n : ℕ) . conforms(a(n)) ∧ conforms(b(n))) ∧ SteadyFrom(a, i + 1) ∧ ¬(∃(k : ℕ) . SteadyFrom(b, k))
~~~

所读回译　任给一段正的初期长度，都可有两条始终合规的历程，初期每一步的行为逐项相同，动机都包含求福。一条从紧接着的那一步起始终具道德价值，另一条始终达不到这样的阶段。

R01-075　一致　初期长 i＋1，两列行动相同且有求福动机。合规贯穿两列，只有首列从指定处起持续有道德价值。

R08-011　一致　初段长 i＋1，行为相同使求福动机也相同。两程一直合规，第一程接着始终有道德价值，第二程永无这样的起点。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (lastingAndExact, pureMoralInterest, merelyByGain : X ⟶ Prop) . (∀(x : X) . lastingAndExact(x) ⟶ pureMoralInterest(x)) ⟶ (∀(x : X) . merelyByGain(x) ⟶ ¬pureMoralInterest(x)) ⟶ ∀(x : X) . merelyByGain(x) ⟶ ¬lastingAndExact(x)
~~~

现行回译　若持久而准确的遵循要求纯粹道德兴趣，单凭利益的行为又没有这项兴趣，则单凭利益达不到这里所要求的遵循。

**[0482](notes/entries/02-KpV.md#0482)**

~~~text
∀(X : 𝒰) (cases : X → Deed) (i : ℕ) . ∃(a, b : Pupil(X)) . Trained(cases, a) ∧ Trained(cases, b) ∧ Evidence(i, a, b) ∧ (∀(n : ℕ) . n < i ⟶ Worth(practice(b, n))) ∧ SteadyFrom(practice(a), 0) ∧ ¬(∃(k : ℕ) . SteadyFrom(practice(b), k)) ∧ ¬Settled(Evidence(i), λ(p : Pupil(X)) . ∃(k : ℕ) . SteadyFrom(practice(p), k))
~~~

所读回译　任给练习集和有限考察期，两名学生都可爱好作判断且逐例评对，考察期内的行为完全相同且都有道德价值，毕生合规表现也相同。其中一人从第零步起每次行动都有道德价值，另一人却从未达到此后每次都有道德价值的状态。这些观察条件决定不了以后能否稳定做到这一点。

R02-023　一致　考察期内行动相同，终身合规性也相同，一人始终有道德价值，另一人此后始终有道德价值的起点却不存在。

R12-013　一致　两人喜好与判断、期内行动和终生合规相同，期内均有道德价值，但一人从零起始终如此，另一人从不稳定，故观察不足以判定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (exercise, distinguishesPurity, groundsHopeOfLastingImpression : X ⟶ Prop) . (∀(x : X) . exercise(x) ⟶ distinguishesPurity(x)) ⟶ (∀(x : X) . exercise(x) ⟶ distinguishesPurity(x) ⟶ groundsHopeOfLastingImpression(x)) ⟶ ∀(x : X) . exercise(x) ⟶ groundsHopeOfLastingImpression(x)
~~~

现行回译　若反复练习使人分辨行为动因的纯粹性，而这样练习和分辨使人有理由期待持久印象，那么这种练习给出上述期待的根据。

**[0548](notes/entries/03-KU.md#0548)**

~~~text
∃(t : Taste(𝔹, 𝔹, 𝟙)) (made : 𝔹 → Prop) (intelligible : 𝔹 → 𝔹 → Prop) (byWill : 𝔹 → Prop) . (∀(x : 𝔹) . AsIf(intelligible, byWill, x) ∧ ¬aim(t, true, x) ∧ Exemplary(t, x)) ∧ (∃(e : 𝔹) . ¬byWill(e)) ∧ ¬Settled(λ(x, y : 𝔹) . ∀(e : 𝔹) . intelligible(x, e) ↔ intelligible(y, e), made)
~~~

所读回译　可使每个对象都至少有一个可理解的解释，且凡可理解的解释都诉诸意志，另有非意志的候选解释。指定的一位判断者对各个对象都未用目的规定判断，人人应赞同，却不能由可理解解释的全表定出对象是否制成。

R01-082　一致　各对象均有可理解解释且皆诉诸意志，另有非意志候选。未用目的限指定者，应赞同遍及人人，解释表不能决定制成与否。

R07-053　一致　每个对象有可理解的解释，凡此类解释都诉诸意志，另有非意志候选。指定者未用目的、人人应赞同及制成与否未定均保留。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(intelligibleOnlyByAnalogy, purposiveInReflection, positsActualEnd : Prop) . (intelligibleOnlyByAnalogy ⟶ purposiveInReflection) ⟶ intelligibleOnlyByAnalogy ⟶ (¬positsActualEnd) ⟶ purposiveInReflection ∧ ¬positsActualEnd
~~~

现行回译　若只能借意志因果性的类比理解这一形式便可在反思中称它合目的，且这里具备此条件而没有设定实际目的，就有未设实际目的的合目的性。

**[0650](notes/entries/03-KU.md#0650)**

~~~text
∃(link : ℕ → ℕ → Prop) (says : 𝟙 → ℕ → Prop) . (∀(n, x : ℕ) . Steps(link, 0, n, x) ⟶ (∃(y : ℕ) . link(x, y))) ∧ (∀(n : ℕ) . Steps(link, 0, n, n + n)) ∧ (∀(n, x : ℕ) . Steps(link, 0, n, x) ⟶ says(⋆, x)) ∧ ¬says(⋆, 1)
~~~

所读回译　可以给出一种联系，从零出发能到达的各项都有下一项。任给 n，走 n 步都有一条路到 n 的两倍。同一个描述涵盖全部可达项，却没有涵盖一。

R05-105　一致　凡可达项都有后继，每个 n 都能经 n 步到 2n，同一个描述覆盖所有可达项而排除一。

R07-064　一致　任意可达项可续行，每个 n 有一条恰走 n 步到 2n 的路。同一描述涵盖所有可达项而排除一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(imageOfEvening, recallsFineDay, animatesCosmopolitanIdea : Prop) . (imageOfEvening ⟶ recallsFineDay) ⟶ (recallsFineDay ⟶ animatesCosmopolitanIdea) ⟶ imageOfEvening ⟶ recallsFineDay ∧ animatesCosmopolitanIdea
~~~

现行回译　若晚景唤起对美好一日的记忆，这一记忆又使临终仍关怀世人的理念生动起来，则诗中的晚景有这两重作用。

**[0705](notes/entries/03-KU.md#0705)**

~~~text
∀(X : 𝒰) (natural, moral : X → Prop) (requires : X → X → Prop) . (∀(x : X) . natural(x) ⟶ (∃(y : X) . requires(x, y))) ⟶ (∀(x : X) . natural(x) ∨ moral(x)) ⟶ (∀(endPoint : X) . FinalEnd(requires, endPoint) ⟶ moral(endPoint) ∧ ¬natural(endPoint))
~~~

所读回译　若每个自然项都有它所要求的条件，且每个候选项都属于自然或道德的范围，则任何不要求任何条件的终极目的都属于道德而不属于自然。

R03-035　一致　终极目的按定义无所要求，排除所有必有所求的自然项后，由范围穷尽可知其属道德。

R09-064　一致　终极目的没有任何所需条件，故排除必有所需的自然项，再由候选范围的穷尽性得到其道德归属。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (requires : X → X → Prop) (natural : X → Prop) . (∀(x : X) . natural(x) ⟶ (∃(y : X) . y ≠ x ∧ requires(x, y))) ⟶ (∀(x : X) . FinalEnd(requires, x) ⟶ ¬natural(x))
~~~

现行回译　若作为自然中有条件的目的都以另一目的为条件，则终极目的不属于这类自然目的。

**[0737](notes/entries/03-KU.md#0737)**

~~~text
∃(chosen : 𝔹 → 𝔹) (felt : 𝔹 → Prop) . (∀(a : 𝔹) . Best(λ(x : 𝔹) . ⊤, λ(x : 𝔹) . 1, chosen(a))) ∧ ¬(∀(a, b : 𝔹) . felt(chosen(a)) ↔ felt(chosen(b)))
~~~

所读回译　两个候选项都可选，都只得一分。两位选择者都能选到最优项，其中一个选到的引起某一感受，另一个选到的没有引起这一感受。

R01-012　一致　两个选项均合格且同分，选择都最优。感受并非处处等价，即一位所选引起该感受而另一位所选没有。

R08-108　一致　两项一律可行且同得一分，两人所选均最优。感受并非处处等值，因而两人所得恰有一方引起该感受。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(communicableCognition, communicableFeeling, presupposesCommonSense : Prop) . (communicableCognition ⟶ communicableFeeling) ⟶ (communicableFeeling ⟶ presupposesCommonSense) ⟶ ¬presupposesCommonSense ⟶ ¬communicableCognition
~~~

现行回译　若认识可普遍传达须以调谐的感受可以传达为条件，感受的传达又预设共通感，则不预设共通感就不能按此说明接受认识的普遍可传达性。

**[0921](notes/entries/04-PhG.md#0921)**

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (s : X → Prop) (xs : List(X)) . Develops(OpenOne(n), Begun(a), s) ⟶ (∃(u : X → Prop) . Develops(OpenOne(n), s, u) ∧ (∀(x : X) . x ∈ xs ⟶ ImpliedByPurpose(n, a, x) ⟶ u(x)))
~~~

所读回译　给定由开端展开所得的一份清单，任给一张有限表，都可以把原清单再展开，使表中凡为目的所要求的项全在所得的新清单内。

R05-033　一致　任给有限表，只要求同一个后续清单收齐其中为目的所要求的项，回译保留了原清单这一出发点。

R10-027　一致　每给一份已展开的清单和一张有限表，便有一份后续清单同时收进表中所有为目的所要求的项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(R, M : 𝒰) (analysed : R → Prop) (separatedOut, sameForm, fixedThought, dependentInWhole, standsOnItsOwn, workOfUnderstanding : R → M → Prop) . (∀(r : R) . analysed(r) ⟶ (∃(m : M) . separatedOut(r,m) ∧ dependentInWhole(r,m) ∧ ¬sameForm(r,m))) ⟶ (∀(r : R) (m : M) . separatedOut(r,m) ⟶ fixedThought(r,m) ∧ workOfUnderstanding(r,m)) ⟶ (∀(r : R) (m : M) . dependentInWhole(r,m) ⟶ workOfUnderstanding(r,m) ⟶ standsOnItsOwn(r,m)) ⟶ (∀(r : R) . analysed(r) ⟶ (∃(m : M) . dependentInWhole(r,m) ∧ ¬sameForm(r,m) ∧ fixedThought(r,m) ∧ standsOnItsOwn(r,m)))
~~~

现行回译　设通常的分析从表象中分离出一个原先依存于整体联系、现在已不具原来表象形式的环节。由这种分析分出的思想规定本身仍旧固定。若知性的分离工作能使原先依存于联系的环节独立存在，那么这个形式已经改变而本身仍旧固定的环节，也就在思维中取得了独立性。

**[0970](notes/entries/05-Enz.md#0970)**

~~~text
∃(done : ℕ → ℕ → Prop) . (∀(i : ℕ) . ∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ done(m, i)) ∧ (∀(n : ℕ) . ∃(i : ℕ) . ¬done(n, i) ∧ done(n + 1, i)) ∧ ¬(∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ (∀(i : ℕ) . done(m, i)))
~~~

所读回译　可安排这样的历程。每一项从某个时刻起始终完成。从每一步到下一步都有此前一步尚未完成的项取得完成。却没有一个时刻，自此所有项都始终完成。

R06-023　一致　各项可有各自永久完成的起点，每一步又有一项刚完成，故没有全体共同永久完成的起点。

R11-041　一致　各项稳定完成的起点可以不同，每步又确有一项由未完转为已完，因而没有全体从此完成的共同起点。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(C, L, I : 𝒰) (knowsLimit : C → L → Prop) (comparesWith : C → L → I → Prop) (ideaOfWhole : I → Prop) (present : C → I → Prop) (beyondLimit : C → L → Prop) . (∀(c : C) (l : L) . knowsLimit(c,l) ⟶ (∃(i : I) . comparesWith(c,l,i) ∧ ideaOfWhole(i))) ⟶ (∀(c : C) (l : L) (i : I) . comparesWith(c,l,i) ⟶ present(c,i)) ⟶ (∀(c : C) (l : L) (i : I) . comparesWith(c,l,i) ⟶ ideaOfWhole(i) ⟶ beyondLimit(c,l)) ⟶ (∀(c : C) (l : L) . knowsLimit(c,l) ⟶ (∃(i : I) . ideaOfWhole(i) ∧ present(c,i) ∧ comparesWith(c,l,i)) ∧ beyondLimit(c,l))
~~~

现行回译　认识的限度要被知道为限度，若须同完整者的理念比较，参加比较的东西又须在意识中，而同完整者相比就已超出这个限度，那么认识限度的当下，意识中已有一个完整者的理念用来比较，意识也已在这一层意义上超出限度。

**[1005](notes/entries/05-Enz.md#1005)**

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(a, b : X) . r(a, b) ⟶ r(b, a)) ⟶ ((∀(a, b, c : X) . r(a, b) ⟶ r(b, c) ⟶ a = c) ↔ (∀(a, b, c : X) . r(a, b) ⟶ r(a, c) ⟶ b = c)) ∧ (∀(n : ℕ) . ∃(z : 𝔹) . steps(λ(x, y : 𝔹) . x ≠ y, n, false, z)) ∧ (∃(a, b, c : ℕ) . a ≠ b ∧ b ≠ c ∧ a ≠ c)
~~~

所读回译　对称关系中，任走两步都回到原项，恰好当每一项至多有一个后继。以不相等为关系，在二值域上从假出发可以走任意有限步。取三个自然数，还可让相邻者都相异且两端也相异。

R01-042　一致　对称性使两步回原项等价于后继至多一个，另两项是二值域中从假可走任意有限步及三个自然数两两相异。

R12-035　一致　对称前提下给出两步回返与后继至多一个的等价，另保留布尔域任意步可走和三个自然数两两相异。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (passesInto, otherTo : X → X → Prop) (other : X → Prop) . (∀(x, y : X) . passesInto(x,y) ⟶ otherTo(y,x)) ⟶ (∀(x, y : X) . otherTo(x,y) ⟶ otherTo(y,x)) ⟶ (∀(x : X) . other(x) ↔ (∃(y : X) . otherTo(x,y))) ⟶ (∀(x, y : X) . passesInto(x,y) ⟶ otherTo(x,y) ∧ otherTo(y,x) ∧ other(x) ∧ other(y))
~~~

现行回译　若某物所变成的是它的他者，而一方对另一方为他者时反过来也如此，凡相对于一项是他者的就有「是一个他者」这一规定，那么在同一次过渡中两端彼此为他者，两端也都有这同一个规定。

**[1071](notes/entries/05-Enz.md#1071)**

~~~text
∃(available : 𝔹 → ℕ → Prop) (sees : 𝔹 → 𝔹 → Prop) (recog : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . available(i, 0)) ∧ (∀(i, j : 𝔹) (t : ℕ) . available(i, t) ⟶ available(j, t + 1)) ∧ (∀(i : 𝔹) (t : ℕ) . available(i, t)) ∧ (∀(w : 𝔹) . sees(w, w)) ∧ (∀(i, j : 𝔹) . i ≠ j ⟶ recog(true, i, j)) ∧ (recog(false, false, true) ∧ ¬recog(false, true, false)) ∧ ¬certain(sees, true, λ(w : 𝔹) . recog(w, true, false))
~~~

所读回译　可让双方的手段起初都可用，任一方本次可用便足以使任一方下次可用，因而一直可用。每个情形都可及自身。当前甲乙互认，但还容许另一情形，乙承认甲而甲不承认乙。所以从当前看，不能确信甲承认乙。

R06-065　一致　两方手段持续可用，各情形可及自身。当前互认而不能确信甲认乙，故可及乙认甲但甲不认乙的情形。

R10-044　一致　双方从初刻起可用，任一方可用又使下次双方可用。两情形各自可及，当前互认，另一可及情形中甲不承认乙，故当前不能确信。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(S, O : 𝒰) (serves, commonCare : S → S → Prop) (worksOn, preserves, lastingMeansFor : S → O → Prop) (overcomesImmediateDesire : S → Prop) . (∀(s, m : S) . serves(s,m) ⟶ commonCare(s,m)) ⟶ (∀(s, m : S) . commonCare(s,m) ⟶ (∃(o : O) . worksOn(s,o) ∧ preserves(s,o))) ⟶ (∀(s : S) (o : O) . worksOn(s,o) ⟶ preserves(s,o) ⟶ lastingMeansFor(s,o)) ⟶ (∀(s, m : S) (o : O) . serves(s,m) ⟶ worksOn(s,o) ⟶ overcomesImmediateDesire(s)) ⟶ (∀(s, m : S) . serves(s,m) ⟶ (∃(o : O) . worksOn(s,o) ∧ preserves(s,o) ∧ lastingMeansFor(s,o)) ∧ overcomesImmediateDesire(s))
~~~

现行回译　若服役关系带来满足需要的共同关切，从而使仆人加工并保存对象，而这样的对象可作持久的手段，那么就能在同一个对象上看到加工、保存和持久使用。若服役中的劳动还使劳动者克服欲望的直接性，仆人自己也经历这种改变。

**[1083](notes/entries/05-Enz.md#1083)**

~~~text
∀(A, B, C : 𝒰) (families : A → Prop) (child : A → B → Prop) (education : B → C → Prop) (independent : C → Prop) . (∀(a : A) . families(a) ⟶ (∃(b : B) . child(a, b))) ⟶ (∀(a : A) (b : B) . child(a, b) ⟶ (∃(c : C) . education(b, c) ∧ independent(c))) ⟶ (∀(a : A) . families(a) ⟶ (∃(c : C) . Through(child, education, a, c) ∧ independent(c)))
~~~

所读回译　假定所论每个家庭都有孩子。另对全部亲子配对一概要求，孩子都能经教育取得某个独立结果。于是所论每个家庭都可经孩子和教育达到某个独立结果。

R01-101　一致　首项限于所论家庭，第二项确实遍及所有亲子配对。Through 和 independent 说的是同一教育结果。

R10-095　一致　第一前提只管所论家庭，第二前提遍及全部亲子配对。结论逐家取孩子和相应的独立教育结果，符合 Through 的定义。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(P, F : 𝒰) (raisedToIndependence, leaves : P → F → Prop) (independent, calledToFoundAFamily : P → Prop) . (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ independent(p)) ⟶ (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ independent(p) ⟶ leaves(p,f)) ⟶ (∀(p : P) (f : F) . independent(p) ⟶ leaves(p,f) ⟶ calledToFoundAFamily(p)) ⟶ (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ leaves(p,f) ∧ calledToFoundAFamily(p))
~~~

现行回译　若在原家庭中达到教养的目的使子女成为独立人格，独立便使他们脱离原家庭中作为子女的生活，并由此有了自己建立家庭的规定，那么这种教养完成时，既有脱离旧家庭的一面，也有指向新家庭的一面。

**[1091](notes/entries/05-Enz.md#1091)**

~~~text
∀(A, B, C : 𝒰) (faith : A → Prop) (worship : A → B → Prop) (reconcile : B → C → Prop) (fulfilled : C → Prop) . (∀(a : A) . faith(a) ⟶ (∃(b : B) . worship(a, b))) ⟶ (∀(a : A) (b : B) . worship(a, b) ⟶ (∃(c : C) . reconcile(b, c) ∧ fulfilled(c))) ⟶ (∀(a : A) . faith(a) ⟶ (∃(c : C) . Through(worship, reconcile, a, c) ∧ fulfilled(c)))
~~~

所读回译　假定每个信仰实例都有礼拜，并对全部礼拜关系一概要求，凡参与其中的礼拜都通向至少一次达到要求的和解。由此，每个信仰实例都能经礼拜达到一次满足要求的和解。

R03-101　一致　第二前提约束全部礼拜关系。每个信仰实例都可取与它相连的礼拜作中项，通向满足要求的和解。

R09-024　一致　第二前提涵盖所有礼拜关系。结论中由同一次礼拜连接信仰与和解，达到要求的正是该次和解。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(F, C, W : 𝒰) (certainty, containsOpposition : F → C → Prop) (cultus : W → F → Prop) (aimsToConfirm, aimsAtReconciliation : W → C → Prop) . (∀(f : F) (c : C) . certainty(f,c) ⟶ containsOpposition(f,c)) ⟶ (∀(w : W) (f : F) (c : C) . cultus(w,f) ⟶ containsOpposition(f,c) ⟶ aimsToConfirm(w,c)) ⟶ (∀(w : W) (c : C) . aimsToConfirm(w,c) ⟶ aimsAtReconciliation(w,c)) ⟶ (∀(w : W) (f : F) (c : C) . cultus(w,f) ⟶ certainty(f,c) ⟶ aimsToConfirm(w,c) ∧ aimsAtReconciliation(w,c))
~~~

现行回译　若信仰在直接确信中也包含主体和所信真理的对立，由此展开的礼拜旨在通过克服对立来证实这确信，而它的具体规定就是和解，那么礼拜所要证实的正是信仰已有的确信，要在同一内容上达到和解。

**[1107](notes/entries/05-Enz.md#1107)**

~~~text
∃(ready : 𝔹 → 𝔹 → Prop) . (∀(c : 𝔹) . ∃(t : 𝔹) . ready(t, c)) ∧ (∀(t : 𝔹) . ∃(c : 𝔹) . ready(t, c)) ∧ ¬(∃(t : 𝔹) . ∀(c : 𝔹) . ready(t, c))
~~~

所读回译　把两项条件放到两个时刻，可以让每项条件都能在某时具备，每时也总有一项具备，却没有一次全部具足。

R06-079　一致　逐条件都有相应时刻，逐时刻也都有可用条件，同时排除存在一个满足全部条件的时刻。

R11-083　一致　每项有具备时刻，每时又有具备项，两个存在见证都可随前项而变，最后排除同一时刻具备全部条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (condition : X → X → Prop) (presupposed, actual : X → Prop) (thing : X) . condition(thing,thing) ⟶ ((∀(c : X) . condition(c,thing) ⟶ presupposed(c)) ⟶ actual(thing)) ⟶ ((∀(c : X) . condition(c,thing) ⟶ presupposed(c)) ↔ presupposed(thing) ∧ (∀(c : X) . condition(c,thing) ⟶ c ≠ thing ⟶ presupposed(c))) ∧ (presupposed(thing) ⟶ (∀(c : X) . condition(c,thing) ⟶ c ≠ thing ⟶ presupposed(c)) ⟶ actual(thing))
~~~

现行回译　若事情本身也是它的一个条件，条件全部具足就意味着事情作为内在内容已被预设，其余各项条件也都已具备，反过来这两者合起来就给出全体条件。按第 147 节，事情于是成为现实。

**[1121](notes/entries/05-Enz.md#1121)**

~~~text
∃(recall : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(c : 𝔹) . ∃(cue : 𝔹) . ∀(attention : 𝔹) . recall(c, cue, attention)) ∧ (∀(c, cue : 𝔹) . recall(c, cue, true) ↔ recall(c, cue, false)) ∧ ¬(∃(c : 𝔹) . ∀(cue : 𝔹) . recall(c, cue, true))
~~~

所读回译　在二值域上可以这样安排唤起关系。每项内容都有一线索可使它无论注意与否都被唤起。固定内容和线索时，注意与否总无差别。却没有一项只要注意了、遇到任何线索都能想起。

R05-038　一致　线索可随内容而选且须通用于注意与否，固定双方时注意无差别，也没有一项能在注意时由任意线索唤起。

R10-056　一致　每项各有一条线索能保证唤起，各项与线索固定后注意与否都无差别，且没有一项能在注意时被所有线索唤起。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(R : 𝒰) (longForgotten, recursInIllness, retained, presentBefore, atDisposalBefore : R → Prop) . (∃(r : R) . longForgotten(r) ∧ recursInIllness(r)) ⟶ (∀(r : R) . longForgotten(r) ⟶ ¬presentBefore(r) ∧ ¬atDisposalBefore(r)) ⟶ (∀(r : R) . recursInIllness(r) ⟶ retained(r)) ⟶ (∃(r : R) . retained(r) ∧ ¬presentBefore(r) ∧ ¬atDisposalBefore(r) ∧ recursInIllness(r)) ∧ ¬(∀(r : R) . retained(r) ⟶ atDisposalBefore(r))
~~~

现行回译　设有久已遗忘的表象在病中再现。在这以前，表象既未呈现于意识，也不能由主体取用。若再现表明它原已保存，就有虽已保存而先前既未意识到又不能取用的表象，保存因而并不足以保证当时能取用。

**[1131](notes/entries/05-Enz.md#1131)**

~~~text
∃(make : 𝔹 → 𝔹 → Prop) (reach : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . ∃(i : 𝔹) . make(i, x)) ∧ (∀(w, i : 𝔹) . reach(w, i, i)) ∧ (∀(i, x : 𝔹) . ∃(j : 𝔹) . reach(true, i, j) ∧ make(j, x)) ∧ (∀(i : 𝔹) . ∃(x : 𝔹) . ¬(∃(j : 𝔹) . reach(false, i, j) ∧ make(j, x)))
~~~

所读回译　有一种两人两物的安排。每件物品都有人生产。每个人总能接触自己。互通时，每人对每件物品都能接触到至少一名生产者。隔断时，每个人都有一件物品，接触不到它的任何生产者。

R03-029　一致　两种状态都能接触自己，互通时每物都有可接触的生产者，隔断时则可因人而异地找出一件例外。

R11-097　一致　生产者逐物存在，自我接触在两种情形都保留。互通时逐人逐物可及，隔断时逐人各有一物的生产者全不可及。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(P, G : 𝒰) (acquires, owns, consentsToTransfer, produces, exchangeableFor : P → G → Prop) (offeredFor : G → G → Prop) . (∀(p : P) (x : G) . acquires(p,x) ⟶ (∃(q : P) . owns(q,x) ∧ consentsToTransfer(q,x))) ⟶ (∀(p : P) (x : G) . acquires(p,x) ⟶ exchangeableFor(p,x)) ⟶ (∀(p : P) (x : G) . exchangeableFor(p,x) ⟶ (∃(y : G) . produces(p,y) ∧ offeredFor(y,x))) ⟶ (∀(p : P) (x : G) . acquires(p,x) ⟶ (∃(q : P) (y : G) . owns(q,x) ∧ consentsToTransfer(q,x) ∧ produces(p,y) ∧ offeredFor(y,x)))
~~~

现行回译　若靠交换取得所需物品须有所有者同意，又须自己有可换取此物的手段，这手段来自本人的劳动，那么在同一次取得中可以同时指出同意让与的所有者和由取得者生产、用作交换的物品。

**[1163](notes/entries/06-GPR.md#1163)**

~~~text
∀(A, X : 𝒰) (canSet : A → X → Prop) (a : A) (x : X) . canSet(a, x) ⟶ (∀(v : Will(A, X)) . ImpliedByPurpose(Volition(canSet), mk(a, none), v) ↔ Develops(Volition(canSet), mk(a, some(x)), v)) ∧ (∃(v : Will(A, X)) . Develops(Volition(canSet), mk(a, none), v) ∧ v ≠ mk(a, none)) ∧ ¬Expresses(result, Retains(λ(v : Will(A, X)) . v = mk(a, some(x))))
~~~

所读回译　若一项内容可自设，则凡从空位起并随意志活动封闭的每个范围都包含的状态，恰是从已设该项可达者。空位还可到达不同状态，且单看末态判不出含末态在内的整个历程中是否出现过该规定。

R05-001　一致　所有含空位的封闭范围的交集恰是从已设该项可达之集，另有异于空位的可达状态，单凭末态判不出该规定曾否出现。

R12-055　一致　空位所有封闭范围的公共部分与已设项的可达集等同，另有异态可达，末态不足以判定包括末态在内的全程是否出现过该项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(W, C : 𝒰) (will : W → Prop) (posits, sublates, returnsThrough : W → C → Prop) . (∀(w : W) . will(w) ⟶ (∃(c : C) . posits(w,c) ∧ sublates(w,c))) ⟶ (∀(w : W) (c : C) . will(w) ⟶ posits(w,c) ⟶ sublates(w,c) ⟶ returnsThrough(w,c)) ⟶ ∀(w : W) . will(w) ⟶ ¬(∀(c : C) . posits(w,c) ⟶ ¬returnsThrough(w,c))
~~~

现行回译　若意志必有设下规定又扬弃这项规定的活动，并通过这种活动返回自身，那么对任何意志，都不能说它没有通过任何一项所设的规定返回自身。

**[1198](notes/entries/06-GPR.md#1198)**

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(right : A → 𝟙 → Prop) (title : A → Prop) . (∀(i, j : A) (x : 𝟙) . right(i, x) ⟶ right(j, x) ⟶ i = j) ∧ (∀(x : 𝟙) . right(a, x)) ∧ title(b) ∧ ¬title(a) ∧ ¬(∃(x : 𝟙) . right(b, x)))
~~~

所读回译　任取相异的甲乙。可使使用权排他，甲享有唯一一项使用权而没有名义权属，乙有名义权属却无一项使用权。

R03-040　一致　使用对象只有一项，甲独享而无名义权属，乙有权属且无使用权，任意两位共用者须相同。

R12-104　一致　使用对象为单元类型，甲对唯一项有排他使用权而无名义，乙有名义且对该项无使用权。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A, X : 𝒰) (allUse, abstractTitle, objectivelyPresent : A → X → Prop) (a, b : A) (x : X) . a ≠ b ⟶ allUse(a,x) ⟶ (∀(i : A) (y : X) . allUse(i,y) ⟶ objectivelyPresent(i,y)) ⟶ (∀(i, j : A) (y : X) . i ≠ j ⟶ allUse(i,y) ⟶ abstractTitle(j,y) ⟶ ¬objectivelyPresent(i,y)) ⟶ objectivelyPresent(a,x) ∧ ¬abstractTitle(b,x)
~~~

现行回译　设这件物的全部用途归甲，甲乙有别。若全部用途使甲的意志在物中得到客观存在，而此时还给乙保留一项空名所有权便要否定甲的意志在物中的客观存在，那么甲的意志在物中得到客观存在，乙不能保有这项空名权属。

**[1200](notes/entries/06-GPR.md#1200)**

~~~text
∀(n : ℕ) . [never : ℕ → Prop ≔ λ(x : ℕ) . ⊥] [atN : ℕ → Prop ≔ λ(t : ℕ) . t = n] ¬never(n + 1) ∧ Evidence(never, atN, n, n + 1) ∧ ¬Evidence(never, atN, n + 1, n + 1) ∧ ¬Expresses(λ(u : ℕ → Prop) . u(n + 1), λ(u : ℕ → Prop) . Evidence(u, never, n, n + 1))
~~~

所读回译　任取相邻的 n 与 n 加一两个时刻。设始终没有使用，只有 n 时刻有标记。含两刻的时段能见意志表现，单看后一刻却见不到。另把标记全部撤去，让使用情况变化，也无法只凭后一刻的使用判定整段是否有使用。

R06-071　一致　只在 n 的标记足以让闭区间有表现而末刻没有，撤去标记后末刻的使用也不足以判定全段。

R10-096　一致　n 处的标记只给含 n 的时段提供证据。撤去标记后，n＋1 处使用相同而 n 处不同，整段有无使用即可相异。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X, T : 𝒰) (marked, abandoned, ownerless : X → Prop) (expression : X → T → Prop) . (∀(x : X) . ¬(∃(t : T) . expression(x,t)) ⟶ abandoned(x)) ⟶ (∀(x : X) . abandoned(x) ⟶ ownerless(x)) ⟶ ∀(x : X) . marked(x) ⟶ ¬(∃(t : T) . expression(x,t)) ⟶ marked(x) ∧ ownerless(x)
~~~

现行回译　标记还在，意志在所论期间却已全无表现。若这表示意志和占有实际上已离开了物，而这样被遗弃的东西成为无主物，那么这件物还留有标记，却已无主。

**[1208](notes/entries/06-GPR.md#1208)**

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(ack : A → A → Prop) . Mutual(ack, a, b) ⟶ ([h : Option(𝔹) → Holding(A) ≔ λ(x : Option(𝔹)) . mk(some(a), some(a))] ∃(give, take : Option(𝔹) → Prop) . (∃(x : Option(𝔹)) . give(x) ∧ ¬take(x)) ∧ (∃(y : Option(𝔹)) . take(y) ∧ ¬give(y)) ∧ (∀(x : Option(𝔹)) . (∃(k : Holding(A)) . Settled(ack, h(x), proposal(a, b, give, take, x), k) ∧ title(k) = some(b) ∧ title(k) ≠ title(h(x))) ↔ x = none)))
~~~

所读回译　甲乙相异，且彼此承认。任给满足这一条件的承认关系，三物起初均由甲占有、归甲所有，都可以安排如下意愿。甲有愿给而乙不取的物，乙有愿取而甲不给的物。恰是第三物可以完成把权属从甲转给乙的手续。

R01-023　一致　三物初始权属与占有均归甲，两种单方意愿互斥，只有 none 对应的第三物满足转归乙的手续。

R10-071　一致　三物起初的权属和占有者均为甲。两种单方意愿各有一物，只有余下的 none 满足转归乙的双向判准。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(W, X : 𝒰) (relates : W → W → X → Prop) (intends : W → X → Prop) (a, b : W) (x : X) . relates(a,b,x) ⟶ (∀(i, j : W) (e : X) . relates(i,j,e) ⟶ intends(i,e) ∧ intends(j,e)) ⟶ (∀(i, j : W) (e : X) . relates(i,j,e) ⟶ i ≠ j) ⟶ (∃(e : X) . intends(a,e) ∧ intends(b,e)) ∧ a ≠ b
~~~

现行回译　双方就这次转让订约。若订约双方共同意愿这一转让，又各自仍是有别的意志，就能指出双方所共同意愿的内容，同时两意志有别。

**[1209](notes/entries/06-GPR.md#1209)**

~~~text
∀(A : 𝒰) (a, b : A) (ack : A → A → Prop) . Mutual(ack, a, b) ⟶ ([h : Holding(A) ≔ mk(some(a), some(a))] ∃(u, v : 𝔹 → Prop) . (∃(k : Holding(A)) . Settled(ack, h, service(a, b, u), k)) ∧ (∃(k : Holding(A)) . Settled(ack, h, service(a, b, v), k)) ∧ ([both : Pact(A) ≔ service(a, b, λ(t : 𝔹) . u(t) ∨ v(t))] (∀(i : A) . consents(both, i)) ∧ Agreed(both) ∧ ¬(∃(k : Holding(A)) . Transfer(h, both, k))))
~~~

所读回译　任取彼此承认的甲乙，起初由甲占有并享有权属。可安排两段服务，各自都能说定，合起来人人都同意且已表达合意，却没有任何有效转让的结果。

R06-035　一致　两份服务分别各有说定的结果，取并集后人人同意且已宣告，但找不到有效转让结果。

R11-023　一致　两项服务都从甲有权属且占有的状态分别说定。取二者之并后全体同意且有声明，仍无转让结果。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (mayBeContracted, alienable, externalByNature, constitutesPerson : X → Prop) . (∀(x : X) . mayBeContracted(x) ⟶ alienable(x)) ⟶ (∀(x : X) . alienable(x) ⟶ externalByNature(x)) ⟶ (∀(x : X) . constitutesPerson(x) ⟶ ¬externalByNature(x)) ⟶ ∀(x : X) . constitutesPerson(x) ⟶ ¬mayBeContracted(x)
~~~

现行回译　契约的对象须是当事人可以让出的东西。若能让出的限于依本性外在的东西，而构成人格的规定不属于这样的外在者，那么构成人格的规定不能是契约的对象。

**[1253](notes/entries/06-GPR.md#1253)**

~~~text
∀(X : 𝒰) (means : X → X → Prop) (x : X) . (∀(y : X) . Develops(means, x, y) ⟶ (∃(z : X) . means(y, z))) ⟶ (∀(level : X → ℕ) . (∀(y, z : X) . means(y, z) ⟶ level(y) < level(z)) ⟶ (∀(n : ℕ) . ∃(y : X) . Develops(means, x, y) ∧ level(x) + n ≤ level(y)) ∧ ¬(∃(bound : ℕ) . ∀(y : X) . Develops(means, x, y) ⟶ level(y) ≤ bound))
~~~

所读回译　若从给定目的可达的每一目的都可通向下一目的，且每走一步某个自然数等级都严格上升，则任给自然数 n，都有可达目的的等级比起点至少高 n 级，因而可达等级没有共同上界。

R04-040　一致　固定逐步升高的等级后，每个 n 都有从 x 可达且至少高 n 的见证，另行否定共同上界。

R11-103　一致　起点可达的每一项都有下一项，等级沿每一步严格上升，故任意 n 都可达到至少起点加 n 的等级，排除了统一上界。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(P : 𝒰) (finiteEnd : P → Prop) (canServe : P → P → Prop) (p : P) . finiteEnd(p) ⟶ (∀(q : P) . finiteEnd(q) ⟶ (∃(r : P) . finiteEnd(r) ∧ canServe(q,r))) ⟶ ∀(n : ℕ) . ∃(f : ℕ → P) . f(0) = p ∧ finiteEnd(f(n)) ∧ (∀(i : ℕ) . i < n ⟶ canServe(f(i),f(i + 1)))
~~~

现行回译　若每个有限目的都能再成为一个有限目的的手段，则从给定的有限目的出发，任取一个有限步数，都可逐步把目的用作下一目的的手段，末项仍是有限目的。

**[1254](notes/entries/06-GPR.md#1254)**

~~~text
[history : (ℕ → 𝔹 → Prop) → ℕ → Prop ≔ λ(p : ℕ → 𝔹 → Prop) (t : ℕ) . p(t, true)] (∃(p, q : ℕ → 𝔹 → Prop) . (∀(n : ℕ) . history(p, n) ∧ history(q, n)) ∧ (∀(n : ℕ) . p(n, false) ∧ ¬q(n, false))) ∧ ¬Expresses(history, Mercenary)
~~~

所读回译　可有两套行动方式。有回报时两者每次都做，撤去回报后第一种每次仍做，第二种每次都不做。仅凭有回报时的全部行动，判不出是否每逢有回报会做，无回报就不做。

R02-063　一致　两套记录在有回报时每次都做，在无回报时恰相反，因而前者的记录无法判定撤去回报是否就不做。

R11-001　一致　有回报时两种做法每次都做，无回报时每次都相反，故仅凭有回报时的全部记录判不出所说的条件关系。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A, E : 𝒰) (valid : E → Prop) (executes, satisfiedIn : A → E → Prop) . (∀(a : A) (e : E) . executes(a,e) ⟶ valid(e) ⟶ satisfiedIn(a,e)) ⟶ ∀(a : A) . (∃(e : E) . executes(a,e) ∧ valid(e)) ⟶ ¬(∀(e : E) . executes(a,e) ⟶ satisfiedIn(a,e) ⟶ ¬valid(e))
~~~

现行回译　若在实行自在自为有效的目的时，行动者也有自己的满足，那么只要他实行过这种目的，就不能说他实行的目的凡有自己的满足在内便都失去这种效力。

**[1500](notes/entries/07-WdL.md#1500)**

~~~text
∃(m, r, d : 𝔹 × 𝔹 → Prop) . (∃(x : 𝔹 × 𝔹) . m(x)) ∧ (∃(y : 𝔹 × 𝔹) . r(y) ∧ ¬d(y)) ∧ Requires(m, r) ∧ (∀(x : 𝔹 × 𝔹) . r(x) ⟶ ¬d(x) ⟶ ¬m(x)) ∧ ¬SameContent(m, λ(x : 𝔹 × 𝔹) . r(x) ∧ d(x))
~~~

所读回译　可在四种情形中作如下安排。有物质必有斥力。有斥力而无引力便没有物质。确有物质存在，也有只具斥力的情形，兼有斥力与引力的范围却不等于有物质的范围。

R05-014　一致　四种情形中既有物质实例又有单具斥力的实例，有物质须具两力，而具两力与有物质并不同外延。

R08-092　一致　物质要求斥力，有斥力而无引力时排除物质。两类见证都在，物质的外延也确实与兼有两力的外延不同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (perceivedMatter, perceivedImpenetrability, perceivedExtension, perceivedCohesion, repulsion, attraction : X → Prop) . (∀(x : X) . perceivedMatter(x) ⟶ perceivedImpenetrability(x) ∧ perceivedExtension(x) ∧ perceivedCohesion(x)) ⟶ (∀(x : X) . perceivedImpenetrability(x) ⟶ repulsion(x)) ⟶ (∀(x : X) . perceivedExtension(x) ⟶ perceivedCohesion(x) ⟶ attraction(x)) ⟶ (∀(x : X) . perceivedMatter(x) ⟶ repulsion(x) ∧ attraction(x))
~~~

现行回译　若感知物质时既感到不可入性，也感到广延和凝聚，且反思能从前者认取斥力，从后两者认取引力，则以所感知的物质为据，两种力都可得出。

**[1518](notes/entries/07-WdL.md#1518)**

~~~text
∀(X, D, S, I : 𝒰) (part : X → X → Prop) (substance : X → Prop) (present : S → X → Prop) (bound : S → I → Prop) (subregion : D → D → Prop) (place : X → D) . (∃(x : X) . substance(x)) ⟶ (∀(s : S) (x : X) . substance(x) ⟶ present(s, x)) ⟶ (∀(s : S) (x, y : X) . present(s, x) ⟶ part(x, y) ⟶ (∃(i : I) . bound(s, i))) ⟶ (∀(d : D) . ∃(e : D) . subregion(d, e)) ⟶ (∀(x : X) (d : D) . subregion(place(x), d) ⟶ (∃(y : X) . part(x, y) ∧ place(y) = d)) ⟶ ¬(∃(s : S) . ∀(x : I) . ¬bound(s, x))
~~~

所读回译　至少有一个实体，每个实体在每种情形下都在场。当时在场的物若有部分，该情形就有某项联结。每个区域都有子区，凡属一物所占区域的子区都有该物的某个部分恰好占据它。则不存在一切联结都撤去的情形。

R02-070　一致　先从实体在场和子区有相应部分取得该情形中的某项联结，结论正是否定有联结全无的情形。

R08-041　一致　每个占区的子区都有对应部分，故在任一情形都有在场实体带有部分，从而至少有一项联结。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X, S : 𝒰) (stripped : S → Prop) (substantial, simple, composite : X → Prop) (remains : S → X → Prop) (spatialPart, occupiesSpace, manifold : X → Prop) . (∃(s : S) . stripped(s)) ⟶ (∀(s : S) . stripped(s) ⟶ (∃(x : X) . substantial(x) ∧ remains(s,x))) ⟶ (∀(s : S) (x : X) . stripped(s) ⟶ remains(s,x) ⟶ ¬composite(x)) ⟶ (∀(x : X) . substantial(x) ⟶ ¬composite(x) ⟶ simple(x)) ⟶ (∀(x : X) . spatialPart(x) ⟶ occupiesSpace(x)) ⟶ (∀(x : X) . occupiesSpace(x) ⟶ manifold(x)) ⟶ (∀(x : X) . manifold(x) ⟶ composite(x)) ⟶ (∀(x : X) . simple(x) ⟶ ¬composite(x)) ⟶ (∃(x : X) . substantial(x) ∧ simple(x) ∧ ¬spatialPart(x))
~~~

现行回译　按正题的条件，撤去一切组合仍有单纯的实体性东西留下。按反题的空间条件，空间中的这些部分都不能单纯。两边若沿用同一对单纯、复合规定，就有一个正题所得的单纯者不在反题所论的空间部分之列。

**[1532](notes/entries/07-WdL.md#1532)**

~~~text
∀(x : Trace) (n, k, u : ℕ) . ∃(xs, ys : List(Trace)) . covers(x, n, n + k, xs) ∧ covers(x, n, n + (k + 1), ys) ∧ len(xs) < len(ys) ∧ measured(u + u, len(xs)) = measured(u, len(ys))
~~~

所读回译　任给基准 x、范围 n、层差 k 和单位值 u，可在 n 加 k 这一层和再细一层，各列一张恰好覆盖同一指定范围的清单。细层的份数严格更多，粗层单位值取两倍 u、细层取 u 时，总值相等。

R03-095　一致　两张清单在相邻层次恰好覆盖同一范围，细层较长，粗层用两倍单位值后两边测量相等。

R09-028　一致　两张清单逐点覆盖同一标记，层次恰差一。细层项数严格增加，按粗层两倍单位计总值相等。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(u, k, n : ℕ) . measured(u · k,n) = measured(u,k · n) ∧ (1 < k ⟶ 0 < n ⟶ n < k · n)
~~~

现行回译　以 k 个旧单位作一个新单位，取 n 个新单位同取 k 乘 n 个旧单位所得相等。若 k 大于一且 n 为正，则用旧单位计的份数严格更多。

**[1547](notes/entries/07-WdL.md#1547)**

~~~text
∀(X : 𝒰) (d : X → ℕ) (x : X) . ∃(e : X × 𝔹 → ℕ) . (∀(a, b : X × 𝔹) . comparisons(λ(z : X × 𝔹) . d(π₁(z)), a, b) ↔ comparisons(e, a, b)) ∧ ¬(∃(recover : ℕ → ℕ → 𝔹) . ∀(z : X × 𝔹) . recover(d(π₁(z)), e(z)) = π₂(z))
~~~

所读回译　在非空论域上，任给一套自然数读数，给各对象另配真假标记而让原读数忽略这个标记，总能选出第二套读数。两套读数对任意两个带标记的对象作出相同的等值比较，但把两套读数同时给出，仍无法对所有对象复原标记。

R01-074　一致　x 保证论域非空，原读数只取第一分量。新旧读数的等值判断一致，却无统一函数复原第二分量。

R11-006　一致　给定 x 保证论域非空。第二读数保留所有等值比较，两读数合用也不存在处处正确的标记复原函数。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(Q : 𝒰) (countOfParts, degreeOfForce, extensive, intensive : Q → Prop) . (∀(q : Q) . countOfParts(q) ⟶ extensive(q)) ⟶ (∀(q : Q) . degreeOfForce(q) ⟶ intensive(q)) ⟶ (∀(q : Q) . extensive(q) ↔ intensive(q)) ⟶ (∀(q : Q) . countOfParts(q) ∨ degreeOfForce(q) ⟶ extensive(q) ∧ intensive(q))
~~~

现行回译　若以部分的数目说量时先给出外延形式，以充满空间的力的程度说量时先给出强度形式，而同一量的规定可以两种形式出现，那么任一说法中的量都能在两面得到规定。

**[1548](notes/entries/07-WdL.md#1548)**

~~~text
∀(unit, offset : ℕ) . 0 < offset ⟶ (∃(v : ℕ → ℕ) . (∀(a, b : ℕ) . measured(unit, a) < measured(unit, b) ↔ v(a) < v(b)) ∧ (∀(a, b : ℕ) . measured(unit, a + b) = measured(unit, a) + measured(unit, b) ∧ v(a + b) ≠ v(a) + v(b)))
~~~

所读回译　任给自然数单位值和正的偏移量，都可另取一种读数。对任意两份数，新读数和原测量给出的严格大小比较相同。原测量在两份数相加时可加，新读数对每一对份数都不满足加法等式。

R03-076　一致　严格大小关系对每对份数双向保持，原测量处处可加，新读数则每一对都违反加法等式。

R12-103　一致　任给单位和正偏移，可取同一读数保持每对份数的严格大小比较，原测量处处可加而新读数每对都不可加。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(T, L, W : 𝒰) (hotter : T → T → Prop) (longer : L → L → Prop) (narrower : W → W → Prop) (length : T → L) (width : T → W) . (∀(u : L) . ¬longer(u,u)) ⟶ (∀(v : W) . ¬narrower(v,v)) ⟶ (∀(a, b : T) . hotter(a,b) ⟶ longer(length(a),length(b)) ∧ narrower(width(a),width(b))) ⟶ (∀(a, b : T) . hotter(a,b) ⟶ length(a) ≠ length(b) ∧ width(a) ≠ width(b))
~~~

现行回译　依原例，温度较高时水银柱较长而陶土柱较细。若没有一物比自己更长或更细，那么这两种外延量各自都能把这两次温度区别开。

**[1589](notes/entries/07-WdL.md#1589)**

~~~text
∀(a : ℕ) . (∀(x, y : ℕ) . sameRatio(⟨x, a · x⟩, ⟨y, a · y⟩)) ∧ (∃(f : ℕ → ℕ) . (∀(n, m : ℕ) . f(n) = f(m) ↔ n = m) ∧ ¬sameRatio(⟨f(1), 1⟩, ⟨f(2), 2⟩) ∧ ¬(∃(p : ℕ) . ∀(n : ℕ) . 0 < n ⟶ parabola(p, ⟨n, f(n)⟩)))
~~~

所读回译　任给自然数 a，在直线 y = ax 上任取两个自然数输入，直接比的交叉乘积相等。另有一个从自然数到自然数的函数 f，输出相同恰好当输入相同。f(1) 与一的比不同于 f(2) 与二的比，也找不到固定自然数 p 让每个正整数 n 都满足 f(n)² = pn。

R04-047　一致　直线部分用交叉乘积，另一个函数须同时单射、两处比值不等，且无一固定 p 适合全部正整数。

R09-068　一致　直线部分只用交叉乘积。另取的同一单射使一、二处之比不同，且无一个 p 使全部正输入都满足抛物线式。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(a, p : ℕ) (u, v : ℕ × ℕ) . proper(u) ⟶ proper(v) ⟶ parabola(p,u) ⟶ parabola(p,v) ⟶ π₁(u) ≠ π₁(v) ⟶ sameRatio(⟨a · π₁(u),π₁(u)⟩,⟨a · π₁(v),π₁(v)⟩) ∧ ¬sameRatio(u,v)
~~~

现行回译　在同一抛物线上取两个横坐标不同的正整数点。用这两个横坐标代入直线 y = ax，所得纵横比相同，原来两点的直接比却不同。

**[1634](notes/entries/07-WdL.md#1634)**

~~~text
∀(u, v : ℕ) . 0 < u ⟶ pairOfMeasures(u, v, 1) = ⟨measured(u, 1), measured(v, 1)⟩ ∧ (∀(n : ℕ) . 1 < n ⟶ measured(u, n) < π₁(pairOfMeasures(u, v, n)))
~~~

所读回译　两单位值都取自然数，第一单位值为正。计数为一时，二量恰为各一单位。计数超过一，第一量便严格大于按第一单位匀速累加的量。

R06-101　一致　计数一时两量分别为 u、v，计数大于一时第一量为 u 乘计数的平方，因 u 为正而超过匀速量。

R11-095　一致　二量分别按平方和一次计数。一时两量各等于自身单位，超过一时第一单位为正保证平方项严格较大。

现行回译　计数为一时，二量恰为各一单位。计数超过一，按平方计的路程就严格大于按第一单位匀速累加的路程。

**[1644](notes/entries/07-WdL.md#1644)**

~~~text
∀(a, b, x : ℕ) . b < a ⟶ 0 < b ⟶ 0 < x ⟶ ([effective : ℕ → 𝔹 → ℕ × ℕ ≔ λ(y : ℕ) (blocked : 𝔹) . ⟨a · x, a · x + (if blocked = true then 0 else b · y)⟩] ∃(y : ℕ) . 0 < y ∧ below(⟨0, 1⟩, effective(y, false)) ∧ below(effective(y, false), ⟨1, 2⟩) ∧ sameRatio(effective(y, true), ⟨1, 1⟩))
~~~

所读回译　规定贡献等于每份能力乘可用量。两种能力都为正，且前者较强。固定较强者的任一正可用量，总能给较弱者选一个正可用量，使前者份额严格处于零与一半之间。此时若排除较弱者的作用，前者便占全部。

R06-095　一致　先固定较强者的正用量，再选较弱者的正用量，使前者份额为正且小于一半，排除较弱者后前者占全部。

R07-068　一致　固定正数 x 后再选正数 y，使 ax 占总贡献的份额在零与一半之间。排除 by 后同一份额变为一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(a, b, x, y : ℕ) . 0 < a ⟶ 0 < b ⟶ 0 < x ⟶ 0 < y ⟶ proper(⟨a · x,b · y⟩) ∧ (a · x = b · y ↔ sameRatio(⟨a,b⟩,⟨y,x⟩)) ∧ (b · y < a · x ↔ below(⟨y,x⟩,⟨a,b⟩)) ∧ (b < a ⟶ a · x = b · y ⟶ x < y)
~~~

现行回译　两种能力 a、b 和用量 x、y 均为正，效力 ax、by 也为正。两者相等，恰在 a 比 b 等于 y 比 x。前者效力较大，恰在能力之比大于用量的倒比。两者效力相等时，能力大的用量较小。

**[1715](notes/entries/07-WdL.md#1715)**

~~~text
∀(X, I, S : 𝒰) (need : I → Prop) (present : X → I → Prop) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(r, s : X → X → Prop) (means : X → Prop) . Means(r, s, genus, means, genus) ⟶ (∀(t : S) (i : I) . need(i) ⟶ Requires(species(t), λ(x : X) . present(x, i))) ⟶ (∀(known : X → I → Prop) . Accurate(known, present) ⟶ (∀(x : X) . genus(x) ⟶ (∀(n : ℕ) . ∃(y : X) . Rounds(Through(r, s), n, x, y) ∧ Complete(need, known, y)))))
~~~

所读回译　假定各个种都在属内，互不重叠且穷尽全属。每个属员都能进入准备步骤，准备的结果都是手段，每个手段都能起作用，所得结果又都归入该属。若各种的每个实例都具备所需的每项规定，且所知与实际逐项相合，从属内任一点出发走任给轮数，就总有一条路使末项所知的规定包含所需各项。

R04-100　一致　分种归属、互斥和穷尽齐全，准备通向手段、作用又回到属内。所知与实情逐项相合后，各起点各轮数均有末项知悉全部所需。

R09-029　一致　各种互斥且穷尽全属，准备与作用每轮都可完成。规定逐项相合，任给轮数后才要求有一条路到达所知齐全的末项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(P, W : 𝒰) (changes, achievedIn, knownIn : P → W → Prop) (objective : W → Prop) . (∀(p : P) (w : W) . changes(p,w) ⟶ achievedIn(p,w) ∧ objective(w)) ⟶ (∀(p : P) (w : W) . objective(w) ⟶ achievedIn(p,w) ⟶ knownIn(p,w)) ⟶ (∀(p : P) . (∃(w : W) . changes(p,w)) ⟶ (∃(w : W) . objective(w) ∧ achievedIn(p,w) ∧ knownIn(p,w)))
~~~

现行回译　若这种行动改变现实，在其中实现目的又使现实被设定为自身实有，而认识在这样的现实中把握已实行的目的，那么便有同一现实既是目的实现之处，也是认识把握这目的之处。

**[1761](notes/entries/07-WdL.md#1761)**

~~~text
∃(seekM, seekT : 𝔹 → Prop) . (∀(x : 𝔹) . seekM(x)) ∧ (∃(x : 𝔹) . seekT(x)) ∧ ¬(∀(x : 𝔹) . seekM(x) ⟶ ¬seekT(x))
~~~

所读回译　可以有两个场合，两处都寻求机械解释，至少一处也寻求目的解释。因此不能说凡寻求机械解释之处都没有寻求目的解释。

R02-049　一致　两处皆寻求机械解释，至少一处也寻求目的解释，故全称排斥式在此例中为假。

R07-014　一致　两个场合均寻求机械解释，至少一个也寻求目的解释，该场合就否定了两种寻求处处互斥。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(X : 𝒰) (material, mechanicallyPossible, seekMechanism, seekEnds : X → Prop) . ¬((∀(x : X) . material(x) ⟶ mechanicallyPossible(x)) ∧ (∃(x : X) . material(x) ∧ ¬mechanicallyPossible(x))) ∧ (((∀(x : X) . material(x) ⟶ seekMechanism(x)) ∧ (∃(x : X) . material(x) ∧ seekEnds(x))) ⟶ (∃(x : X) . material(x) ∧ seekMechanism(x) ∧ seekEnds(x)))
~~~

现行回译　把两项都读成关于产生之可能性的断言，则凡是物质的都可由机械规律产生，同有些不能这样产生相抵触。按反思准则读，若一切都应探求机制，有些还应探求终因，则有些形式须同时作这两种考察。

**[1780](notes/entries/07-WdL.md#1780)**

~~~text
∃(r, p : 𝔹 → 𝔹 → Prop) . Arises(r, false, true) ∧ Arises(r, true, false) ∧ (∀(z : 𝔹) . Arises(r, false, z) ↔ Arises(r, true, z)) ∧ (∀(i : 𝔹) . p(false, i) ⟶ p(true, i)) ∧ Difference(p(true), p(false))
~~~

所读回译　可以安排两个位置，分别标为假和真。两处互相可达，可达范围也相同。假位有的规定，真位都有，真位还至少多出一项。

R06-047　一致　两处互相可达且可达范围相同，假位的规定都见于真位，Difference 还给出真位独具的规定。

R11-026　一致　两处相互可达且可达范围相同，假位的规定在真位都有，另有一项仅真位具备。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(S, C : 𝒰) (conclusion, beginning : S → C → Prop) (returnsToStart : C → S → Prop) . (∀(s : S) (c : C) . conclusion(s,c) ⟶ returnsToStart(c,s)) ⟶ (∀(s : S) (c : C) . conclusion(s,c) ⟶ returnsToStart(c,s) ⟶ (∃(t : S) . t ≠ s ∧ beginning(t,c))) ⟶ (∀(s : S) . (∃(c : C) . conclusion(s,c)) ⟶ (∃(c : C) (t : S) . t ≠ s ∧ conclusion(s,c) ∧ returnsToStart(c,s) ∧ beginning(t,c)))
~~~

现行回译　若一门科学的结尾返回它自己的开端，又在这一返回中开出另一环节，那么能指出同一内容既收束这一门、回到它的开端，又构成另一门科学的开端。

**[1796](notes/entries/08-Frege.md#1796)**

~~~text
∃(f : ℕ → ℕ → ℕ) . (rightStep(f) ∧ (∀(a : ℕ) . f(a, 0) = a + 1)) ∧ (∀(g : ℕ → ℕ → ℕ) . rightStep(g) ⟶ (∀(a : ℕ) . g(a, 0) = a + 1) ⟶ g = f)
~~~

所读回译　把自然数当作从零开始的下标。恰有一个二元运算 f 同时满足两点。右下标为零时，f(a, 0) 是 a 加一。右下标每增加一，运算结果也增加一。

R04-011　一致　右下标递增的等式与零处取值共同限定 f，凡满足二者的 g 都等于它，故可说恰有一个。

R11-054　一致　存在运算同时满足零位取 a 加一和右位递增规则，任一同样满足两条的运算都等于它，故有唯一性。

现行回译　以零为首项下标，若再规定右下标为零时，和的下标是左下标的后继，就恰有一个运算满足这条规定与前一条递推式。

**[1860](notes/entries/08-Frege.md#1860)**

~~~text
∀(B : 𝒰[v]) . ∃(R : ℕ → ℕ → Prop) . (∀(x : ℕ) . R(x, x)) ∧ (∀(x, y : ℕ) . R(x, y) ⟶ R(y, x)) ∧ (∀(d : ℕ → B) . ¬presents(R, d))
~~~

所读回译　任给值域 B，自然数上都能取一种自反而对称的关系，使任一取值于 B 的函数都不能以函数值相等表示这项关系。

R05-046　一致　值域先任取，再选一个自反对称关系，最后排除所有用函数值相等逐对刻画该关系的函数。

R11-063　一致　先给值域再选自然数上的自反对称关系，排除的是一切用该值域的函数值相等来逐对表示此关系的办法。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(Line : 𝒰[u]) (Direction : 𝒰[v]) (parallel : Line → Line → Prop) (a, b, c : Line) . parallel(a,c) ⟶ parallel(b,c) ⟶ ¬parallel(a,b) ⟶ ¬(∃(d : Line → Direction) . presents(parallel,d))
~~~

现行回译　若 a、b 都平行于 c 却不彼此平行，就没有一种方向指派能把平行写成方向相等。

**[1901](notes/entries/08-Frege.md#1901)**

~~~text
∀(limit : ℕ) . [R : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . x + 1 = y] Follows(R, 0, limit + 1) ∧ (∀(k : ℕ) . k ≤ limit ⟶ ¬travel(R, 0, k, limit + 1))
~~~

所读回译　给定任意自然数上限 n，按自然数后继关系，n 加一跟随零。从零出发走任何不超过 n 的步数都到不了 n 加一。

R03-009　一致　对任意 n，跟随关系成立的终点是 n 加一，排除的则是从零走 k 步且 k 不超过 n 的全部情形。

R08-070　一致　后继关系下目标为上限加一。它确实跟随零，却对每个不超上限的步数都不可达。

现行回译　给定 n，按自然数后继关系，n＋1 跟随零，而从零出发走至多 n 步到不了 n＋1。

**[1921](notes/entries/08-Frege.md#1921)**

~~~text
∀(A : 𝒰) (k : ℕ) . ∃(j : ℕ) . ¬seen(k, 0, j) ∧ seen(k + 1, 0, j) ∧ (∀(d : ℕ → A) . D(given(d) ⟶ d(0) = d(j)) ∧ (given(d) ↔ given(d) ∧ d(0) = d(j)))
~~~

所读回译　从相邻名称的同一出发，每轮可把两条已认出的同一接起来。任给轮数 k，都有一个编号 j，零号与 j 号的同一在第 k 轮尚未认出，第 k 加一轮已经认出。对每种解释，从原条件推出这条同一的条件句在演算 D 中可证。把这条同一加入原条件也不改变满足者。

R05-103　一致　j 随轮数选定且先于解释，两个相邻轮次的识别结果相反，每种解释下又兼有 D 可证性和满足条件不变。

R11-044　一致　第 k 轮到下一轮新认出的同一先固定编号 j，再对所有解释给出 D 内可证性与加入该同一后满足条件不变。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A : 𝒰) (C : Counting(A,A)) (m : A) . (Counting.Next(C,m,one(C)) ↔ m = Counting.zero(C)) ∧ ¬Counting.Next(C,m,Counting.zero(C))
~~~

现行回译　任给 m，m 紧邻在一之前恰好是说 m 等于零。没有 m 紧邻在零之前。

**[1924](notes/entries/08-Frege.md#1924)**

~~~text
∃(R : ℕ → ℕ → Prop) . Follows(R, 0, 1) ∧ Follows(R, 0, 2) ∧ ¬(Follows(R, 2, 1) ∨ 2 = 1 ∨ Follows(R, 1, 2))
~~~

所读回译　可在自然数上给出一种关系，使一和二都跟随零，却既不相等，也不互相跟随。

R04-044　一致　同一关系下，一和二都跟随零。否定括住整个析取，排除了两个方向的跟随及相等。

R09-005　一致　一和二都从零出发取得跟随关系。最后的否定覆盖三项析取，排除了相等和两个方向的跟随。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A : 𝒰[u]) (child : A → A → Prop) (parent, y, z : A) . child(parent,y) ⟶ child(parent,z) ⟶ y ≠ z ⟶ Follows(child,parent,y) ∧ Follows(child,parent,z) ∧ ¬(∀(p, m, n : A) . child(p,m) ⟶ child(p,n) ⟶ m = n)
~~~

现行回译　以「后项是前项的孩子」为关系，若有两个不同的孩子，他们都跟随同一亲本，所取关系也就不是单值的。

**[1930](notes/entries/08-Frege.md#1930)**

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . Unique(R) ⟶ Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

所读回译　若关系 R 单值，且 m、y 都沿 R 跟随同一项 x，则在以下三项中至少有一项成立。m 跟随 y，y 与 m 同一，或 y 跟随 m。

R04-107　一致　两个跟随项共用起点 x。单值性下，结论列出 y 到 m、二者同一、m 到 y 的包容析取。

R11-055　一致　单值关系下两个跟随项共有起点 x，结论包括两种跟随方向和相等，中文只要求至少一种成立。

现行回译　若关系单值，m、y 均跟随 x，那么 y 在 m 以前，与 m 相同，或在 m 以后。

**[1932](notes/entries/08-Frege.md#1932)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)
~~~

所读回译　演算 D 可证「若 a 足以推出 b，c 足以推出 a，则 c 足以推出 b」。

R01-085　一致　在 D 中先给 a 到 b，再给 c 到 a，经同一中项 a 得到 c 到 b 的蕴涵。

R11-059　一致　两条规则以 a 为共同中项，先由 c 到 a，再到 b，所得条件句从 c 指向 b。

现行回译　由 a 得 b，由 c 得 a，便可由 c 得 b。

**[1933](notes/entries/08-Frege.md#1933)**

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ (d ⟶ e) ⟶ a ⟶ b ⟶ c ⟶ e)
~~~

所读回译　演算 D 可证「若由 a、b、c 可得 d，由 d 可得 e，则按原次序给出 a、b、c 可得 e」。

R05-057　一致　由原来的三项依次取得 d 后再推到 e，a、b、c 的顺序在合成后的条件句中未变。

R07-002　一致　先给出由三项得 d 的条件和从 d 到 e 的条件，再依次保留 a、b、c 得 e。

现行回译　若依次有 a、b、c 可以得 d，而 d 可以得 e，那么给出 a、b、c 即可得 e。

**[1934](notes/entries/08-Frege.md#1934)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (d ⟶ c) ⟶ a ⟶ (¬b ⟶ d) ⟶ c)
~~~

所读回译　演算 D 可证「若由 a、b 可得 c，且由 d 可得 c，那么给出 a 后，若非 b 足以得 d，就有 c」。

R06-108　一致　由 a、b 或单独由 d 均可得 c，给定 a 后再有非 b 到 d 的条件，便可推出 c。

R11-039　一致　由 a、b 可得 c，又有 d 到 c 的规则，给 a 后只需假设非 b 可得 d 即能得 c。

现行回译　若由 a、b 可得 c，由 d 也可得 c，那么给出 a 和「非 b 则 d」即可得 c。

**[1935](notes/entries/08-Frege.md#1935)**

~~~text
∀(b : Prop) (A : 𝒰) (P : A → Prop) (x : A) . D((∀(t : A) . P(t)) = b ⟶ b ⟶ P(x))
~~~

所读回译　演算 D 可证「若『所有 t 都有 P』与 b 内容同一，且给出 b，就有 P(x)」。

R02-103　一致　与 b 判为同一的是整个全称命题，另需给出 b 本身，所得才是特定的 P(x)。

R12-017　一致　与 b 同一的是全称命题，给 b 后可就指定的 x 实例化，并未把等式写成 P(x) 与 b 同一。

现行回译　若「所有 t 都有 P」与 b 内容同一，又有 b，即得 P(x)。

**[1936](notes/entries/08-Frege.md#1936)**

~~~text
∀(A : 𝒰) (x, y : A) (P, Q : A → Prop) (R : A → A → Prop) . D(H(R, λ(t : A) . ¬P(t) ⟶ Q(t)) ⟶ P(x) ⟶ S(R, x, y) ⟶ ¬P(y) ⟶ Q(y))
~~~

所读回译　演算 D 可证「若『非 P 则 Q』这个整体沿 R 遗传，且有 P(x)、y 跟随 x、非 P(y)，则有 Q(y)」。

R04-083　一致　遗传的是非 P 蕴涵 Q 这一复合性质，x 上给定 P，跟随 x 的 y 上给定非 P，故在 y 得 Q。

R12-004　一致　沿 R 遗传的是整个「非 P 则 Q」，起点有 P，跟随者 y 无 P，结论落在 Q(y)。

现行回译　若「非 P 则 Q」整体沿 R 遗传，又有 P(x)、y 跟随 x，以及非 P(y)，则得 Q(y)。

**[1937](notes/entries/08-Frege.md#1937)**

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(S(R, x, y) ⟶ R(y, z) ⟶ S(R, x, z))
~~~

所读回译　演算 D 可证「若 y 跟随 x，z 又是 y 的一个直接结果，则 z 跟随 x」。

R02-057　一致　第一步为跟随，第二步为单步关系，结论是 z 跟随原起点 x，三者对应。

R08-039　一致　y 跟随 x 写作 Sxy，随后 Ryz 是从 y 到 z 的一步，接起来得到 z 跟随 x。

现行回译　若 y 跟随 x，z 又是 y 的一个直接结果，则 z 跟随 x。

**[1938](notes/entries/08-Frege.md#1938)**

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(H(R, W(R, x)))
~~~

所读回译　演算 D 可证「『属于始于 x 的系列』这一性质沿 R 遗传」。

R01-037　一致　固定 x 后，W(x,·) 是含首项的系列性质，H 断定它传给每个直接结果，外层保留 D 可证性。

R12-025　一致　将起点 x 固定，W 关于末项的性质就是属于该系列，外层 H 断定该性质沿 R 遗传。

现行回译　「属于始于 x 的系列」这一性质沿 R 遗传。

**[1939](notes/entries/08-Frege.md#1939)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

所读回译　演算 D 可证「若 R 单值，且从 y 经 R 一步到 x，m 又跟随 y，则 m 属于始于 x 的系列」。

R05-080　一致　从 y 一步到 x 与 m 跟随 y 的方向准确，单值性下的结论是允许包含 x 本身的 W 系列。

R11-005　一致　单值性与从 y 到 x 的一步都作前提，再给 m 跟随 y，结论是 m 属于从 x 开始的系列。

现行回译　若 R 单值，从 y 经 R 一步到 x，m 又跟随 y，那么 m 属于始于 x 的系列。

**[1940](notes/entries/08-Frege.md#1940)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ C(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

所读回译　在指定的演算 D 中可推出这条条件句。若 R 单值，y 与 m 可比较，且从 y 经 R 一步到 x，那么 x 与 m 可比较。

R03-071　一致　单值性之下，固定比较对象 m，从可比的 y 沿 R 走一步到 x，结论是 x 仍与 m 可比。

R09-075　一致　这里单值性是 R 的性质。固定 m，先有 y 与 m 可比，再经 y 到 x 的一步，D 中推出 x 与 m 可比。

现行回译　若 R 单值，y 与 m 可比较，且从 y 经 R 一步到 x，那么 x 与 m 可比较。

**[1941](notes/entries/08-Frege.md#1941)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y))
~~~

所读回译　演算 D 可证「若 R 单值，m 跟随 x，y 也跟随 x，则只要 m 不跟随 y，y 就属于始于 m 的系列」。

R02-073　一致　C(m,y) 展开为 m 不跟随 y 则 y 属于 m 的系列，中文没有把这两个方向颠倒。

R10-029　一致　展开 C(m,y) 得“若 m 不跟随 y，则 Wmy”。两个跟随关系的共同起点均为 x，且以 R 单值为前提。

现行回译　若 R 单值，m 跟随 x，y 也跟随 x，则只要 m 不跟随 y，y 就属于始于 m 的系列。

**[1946](notes/entries/08-Frege.md#1946)**

~~~text
Unique(loopOnly) ∧ (∀(z : Point) . tests(Start(tests, loopOnly, z))) ∧ After(tests, loopOnly, stem, left) ∧ After(tests, loopOnly, stem, right) ∧ ¬Compare(tests, loopOnly, left, right) ∧ ¬tests(Compare(tests, loopOnly, left))
~~~

所读回译　三点中只让茎点自环，关系单值。含茎点的性质须含全体才获许可。每个含首项的系列都获准。两个孤点都跟随茎点，彼此却不可比。「可与左孤点比较」这一性质本身也未获许可。

R03-087　一致　许可条件只约束含茎点的性质，各点的 Start 都获准，两个孤点虽跟随茎点却不可比，末项还否定比较性质获准。

R11-082　一致　许可检验规定含茎点即含全体。所有含首项系列获准，两孤点均跟随茎点却不可比，与左点可比的性质也未获准。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A : 𝒰[u]) (a : A) (xs : List(A)) (heap : (A → Prop) → Prop) . once(List.cons(a,xs)) ⟶ heap(entries(List.cons(a,xs))) ⟶ Hereditary(takeBean,heap) ⟶ (∃(b : A) . heap(λ(t : A) . t = b)) ∧ heap(λ(_ : A) . False)
~~~

现行回译　把一堆豆子逐颗列出，起初至少有一颗。若每次取去一颗都保留「是堆」，则剩一颗和一颗不剩的情形都得算作堆。

**[1989](notes/entries/08-Frege.md#1989)**

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) (x, y : O ⊎ Name) . mixed(old, x, y) ↔ (∀(p : Sentence(Option(O ⊎ Name), O)) . truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, x)), oldValue ∘ old, p) ↔ truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, y)), oldValue ∘ old, p))
~~~

所读回译　从旧名和新名合成的范围内任取两个名字。按给定规则比较为同一，恰好当在所列句法中用前一名字填满空位和用后一名字填满空位，每个句子的真值都保持不变。

R02-051　一致　在合并名字域中任取两名，填换所有空位而保持各句真值与按混合规则判同互为充要。

R11-019　一致　两种解释只改空位的默认名字，旧名解释不变。所有句子的真值不变与混合同一判准双向对应。

现行回译　新旧名中的任意两个名字按给定规则同指，当且仅当用其中任何一个填满各处空位，所得语句真值相同。

**[2038](notes/entries/08-Frege.md#2038)**

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(n : ℕ) . F(listMembers(h, n))
~~~

所读回译　若 F 在自然数中无上界，从零号起取满足 F 的第一项，此后每次从刚取得的数加一开始找。无论到第几项，取到的数都满足 F。

R05-081　一致　listMembers 从零起逐次找不低于前项加一的最小见证，所断言的 F 对每个编号的取值都成立。

R08-081　一致　listMembers 先取从零算起的最小合格数，随后从前项加一再找，公式断定每项都合格。

现行回译　若 F 在自然数中无上界，先取满足 F 的最小项，此后每次从刚取得的数加一开始找。列到的每一项都满足 F。

**[2050](notes/entries/08-Frege.md#2050)**

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (xs : List(A)) . ¬entries(xs, a) ⟶ Next(C, count(C, entries(xs)), count(C, entries(a ∷ xs)))
~~~

所读回译　若 a 在原表中从未出现，将它添在表头，新表中出现过的对象之数便紧随原表中出现过的对象之数。

R04-088　一致　按是否出现在表中的谓词计数。a 原先未出现，添在表头后，Next 依次取原表计数和新表计数。

R08-042　一致　entries 描述出现过的对象。表头加上原来不存在的 a 后，Next 以旧计数在前、新计数在后。

现行回译　若 a 从未在表中出现，把它添在表头，新表所列对象的数便紧随旧表所列对象的数。

**[2095](notes/entries/08-Frege.md#2095)**

~~~text
∀(a, b : Prop) . D(a ⟶ b ⟶ a)
~~~

所读回译　演算 D 可证「给出 a 后，不论再给什么 b，仍得 a」。

R05-104　一致　两项前提依次是 a 与任意 b，D 所证的结论仍取第一项 a，符合回译中的「仍得」。

R10-007　一致　先给 a，再给任意 b，末项仍是最初的 a，正合两层蕴涵。

现行回译　给出 a 后，不论再给什么 b，仍可得 a。

**[2096](notes/entries/08-Frege.md#2096)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

所读回译　演算 D 可证「若由 a 再给 b 能得 c，又由 a 能得 b，则给一次 a 就能得 c」。

R05-101　一致　两个条件句共用 a，先取得 b 再得到 c，最后的前提串确实只写一次 a。

R08-030　一致　先有 a 与 b 合推 c 和 a 单推 b 两条规则，最后只列一个 a 作前提即可得到 c。

现行回译　若由 a 和 b 可得 c，又由 a 能得 b，则单凭 a 便能得 c。

**[2097](notes/entries/08-Frege.md#2097)**

~~~text
∀(a, b, c : Prop) . D((b ⟶ c) ⟶ (a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

所读回译　演算 D 可证「给定 b 足以得 c，再给由 a、b 得 c 的规则及 a 足以得 b 的规则，便有 a 足以得 c」。

R04-070　一致　从 b 得 c、从 a 和 b 得 c、从 a 得 b 三条规则均列作前提，最终推出 a 足以得 c。

R11-072　一致　除 b 推 c 外还给出 a、b 推 c 和 a 推 b 两条规则，三项并未省去，所得为 a 推 c。

现行回译　给定 b 足以得 c，再给由 a、b 得 c 的规则及 a 足以得 b 的规则，便有 a 足以得 c。

**[2098](notes/entries/08-Frege.md#2098)**

~~~text
∀(a, b, c : Prop) . D(((b ⟶ c) ⟶ a ⟶ b ⟶ c) ⟶ (b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

所读回译　演算 D 可证「若从『b 则 c』可以得到『a、b 则 c』，那么有『b 则 c』与『a 则 b』就有『a 则 c』」。

R04-028　一致　首项允许把从 b 推 c 的规则扩充为由 a、b 推 c，后半再由 b 推 c 与 a 推 b 得到 a 推 c。

R09-096　一致　外层先以能在 b 推 c 前附加 a 为条件，再以 b 推 c、a 推 b 为据，所得是完整的 a 推 c。

现行回译　若从「b 则 c」可以得到「a、b 则 c」，那么有「b 则 c」与「a 则 b」就有「a 则 c」。

**[2099](notes/entries/08-Frege.md#2099)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ (d ⟶ b) ⟶ d ⟶ c)
~~~

所读回译　演算 D 可证「若 a、b 可得 c，先给 a，再由 d 足以得 b 和 d，得到 c」。

R02-094　一致　先保留 a，再给从 d 得 b 的条件和 d 本身，就能补足原规则所需的 b。

R08-043　一致　先给 a，再给从 d 推 b 的规则和 d 本身，恰好补齐原来推出 c 还需要的 b。

现行回译　若由 a、b 可得 c，则给出 a 之后，凭「由 d 得 b」与 d 就能得 c。

**[2100](notes/entries/08-Frege.md#2100)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b) ⟶ (c ⟶ d ⟶ a) ⟶ c ⟶ d ⟶ b)
~~~

所读回译　演算 D 可证「若 a 可得 b，且 c、d 可得 a，则 c、d 可得 b」。

R06-104　一致　以 c、d 共同推出 a，再凭 a 推出 b，所得的联合前提仍为 c 和 d。

R09-058　一致　在 c、d 之下先可取得 a，继而按第一条件取得 b。最终仍以 c、d 为前提，次序无误。

现行回译　若由 a 可得 b，且由 c、d 可得 a，则由 c、d 可得 b。

**[2101](notes/entries/08-Frege.md#2101)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ b ⟶ a ⟶ c)
~~~

所读回译　演算 D 可证「若依次给出 a、b 可得 c，则依次给出 b、a 也可得 c」。

R01-088　一致　D 所证把先 a 后 b 的条件句改为先 b 后 a，结论 c 及两个前提的内容均不变。

R10-098　一致　结论把给 a、再给 b 改为给 b、再给 a，两次推出的命题都是 c。

现行回译　若依次给出 a、b 可得 c，则依次给出 b、a 也可得 c。

**[2102](notes/entries/08-Frege.md#2102)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)
~~~

所读回译　演算 D 可证「先由 a 能得 b，再由 b 能得 c，便有 a 能得 c」。

R04-082　一致　两个蕴涵共享中间项 b，D 中按从 a 到 b、从 b 到 c 的次序合成从 a 到 c 的推演。

R07-015　一致　前一蕴涵的后件 b 接上后一蕴涵的前件，所得是由 a 推出 c。

现行回译　若由 a 能得 b，再由 b 能得 c，便有 a 能得 c。

**[2103](notes/entries/08-Frege.md#2103)**

~~~text
∀(a, b, c, d : Prop) . D(((a ⟶ b ⟶ c) ⟶ d) ⟶ (b ⟶ a ⟶ c) ⟶ d)
~~~

所读回译　演算 D 可证「若凭『a、b 则 c』能得 d，那么凭『b、a 则 c』也能得 d」。

R04-052　一致　可用来取得 d 的前提本身是个条件句，交换的是这个内层条件句的 a、b，外层结论 d 不变。

R10-051　一致　外层结论始终是 d，交换的是提供给外层推理的条件句中 a 和 b 的顺序。

现行回译　若凭「a、b 则 c」能得 d，那么凭「b、a 则 c」也能得 d。

**[2104](notes/entries/08-Frege.md#2104)**

~~~text
∀(a, b, c : Prop) . D(((a ⟶ b) ⟶ c) ⟶ b ⟶ c)
~~~

所读回译　演算 D 可证「若『a 则 b』是得到 c 的充分条件，则只给 b 就足以得到 c」。

R04-024　一致　先假定整个条件句“a 则 b”足以得 c，继而在这个假定下，单给 b 便能得 c。

R10-047　一致　由条件句 a→b 整体能推 c 是前提，所获结论为给 b 即可得 c，无须另给 a。

现行回译　若有「a 则 b」便足以推出 c，那么给 b 便足以推出 c。

**[2105](notes/entries/08-Frege.md#2105)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ a ⟶ c ⟶ b ⟶ d)
~~~

所读回译　演算 D 可证「可把依次从 a、b、c 得 d 的条件句，改成依次从 a、c、b 得 d」。

R01-019　一致　由第一条三重条件句推出第二条，只交换 b、c 的位置，a 和结论 d 均不动。

R12-039　一致　a 仍居首，第二、第三个前件 b 和 c 对调，末项 d 保持不变。

现行回译　可把依次从 a、b、c 得 d 的条件句改成依次从 a、c、b 得 d。

**[2106](notes/entries/08-Frege.md#2106)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ c ⟶ a ⟶ b ⟶ d)
~~~

所读回译　演算 D 可证「由 a、b、c 得 d 的次序可改成 c、a、b」。

R02-064　一致　原三项 a、b、c 变为 c、a、b，保留了 d 这个目标。

R09-102　一致　D 中将第三条件 c 移至第一位，留下 a 在 b 之前，原有前提和结论 d 都不变。

现行回译　从 a、b、c 得 d 的次序可改成 c、a、b。

**[2107](notes/entries/08-Frege.md#2107)**

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ a ⟶ d ⟶ b ⟶ c ⟶ e)
~~~

所读回译　演算 D 可证「从 a、b、c、d 得 e 的次序可改成 a、d、b、c」。

R05-007　一致　D 所证的重新排列保留首项 a，把 d 移到 b、c 之前，最后仍推出 e。

R08-035　一致　原规则按 a、b、c、d 取用，改排后 d 移到 a 后面，b 仍先于 c，目标同为 e。

现行回译　从 a、b、c、d 得 e 的次序可改成 a、d、b、c。

**[2108](notes/entries/08-Frege.md#2108)**

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ d ⟶ a ⟶ b ⟶ c ⟶ e)
~~~

所读回译　演算 D 可证「从 a、b、c、d 得 e 的次序可改成 d、a、b、c」。

R06-081　一致　由四前提得 e 的式子把 d 从末位移到首位，a、b、c 的先后保持不动。

R12-053　一致　d 从第四位移到首位，其他前件仍依次为 a、b、c，整句保持结论 e。

现行回译　从 a、b、c、d 得 e 的次序可改成 d、a、b、c。

**[2109](notes/entries/08-Frege.md#2109)**

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ a ⟶ b ⟶ d ⟶ c ⟶ e)
~~~

所读回译　演算 D 可证「从 a、b、c、d 得 e 的次序可改成 a、b、d、c」。

R02-022　一致　前两项 a、b 保持位置，只交换给定 c 与 d 的次序，结论 e 未变。

R09-015　一致　D 证明的换序保留前两项 a、b 及结论 e，只交换第三、第四项 c、d。

现行回译　从 a、b、c、d 得 e 的次序可改成 a、b、d、c。

**[2110](notes/entries/08-Frege.md#2110)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ b ⟶ c ⟶ a ⟶ d)
~~~

所读回译　演算 D 可证「从 a、b、c 得 d 的次序可改成 b、c、a」。

R04-005　一致　原规则依次接受 a、b、c，新规则先收 b、c，最后收 a，所得仍是 d。

R07-111　一致　将首项 a 移到另两项之后，b、c 的先后次序不变，最后得到的仍为 d。

现行回译　从 a、b、c 得 d 的次序可改成 b、c、a。

**[2111](notes/entries/08-Frege.md#2111)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (d ⟶ a) ⟶ b ⟶ d ⟶ c)
~~~

所读回译　演算 D 可证「若 a、b 可得 c，又由 d 可得 a，按 b、d 次序即可得到 c」。

R04-076　一致　由 d 可得 a，在原有的 a、b 推出 c 的规则下，改为依次给 b、d 仍能推出 c。

R08-091　一致　第二条规则由 d 得 a，接着按 b、d 的顺序给出两项输入，即可用第一条规则取得 c。

现行回译　若由 a、b 可得 c，又由 d 可得 a，按 b、d 次序即可得到 c。

**[2112](notes/entries/08-Frege.md#2112)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (c ⟶ d) ⟶ a ⟶ b ⟶ d)
~~~

所读回译　演算 D 可证「若 a、b 可得 c，且 c 可得 d，则 a、b 可得 d」。

R06-074　一致　从 a、b 得 c，再接 c 到 d 的条件，保留原来的两个前提即可得 d。

R07-060　一致　从 a、b 到 c 的二前件次序不变，再接 c 到 d 的条件，得到由同样两项推出 d。

现行回译　若由 a、b 可得 c，且由 c 可得 d，则由 a、b 可得 d。

**[2113](notes/entries/08-Frege.md#2113)**

~~~text
∀(a, b, c, d : Prop) . D(((a ⟶ b) ⟶ c) ⟶ (a ⟶ d) ⟶ (d ⟶ b) ⟶ c)
~~~

所读回译　演算 D 可证「若有『a 则 b』便可得 c，则依次有『a 则 d』『d 则 b』即可得 c」。

R03-034　一致　a 到 d 再到 b 合成的是整个「a 则 b」，用它作首项所需的前件方能得 c。

R12-012　一致　首个条件以整个 a 推出 b 为前件，随后 a 到 d、d 到 b 两句合起来正能提供它。

现行回译　若有「a 则 b」便可得 c，则依次有「a 则 d」「d 则 b」即可得 c。

**[2114](notes/entries/08-Frege.md#2114)**

~~~text
∀(a, b, c, d, e, f : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e ⟶ f) ⟶ a ⟶ b ⟶ c ⟶ e ⟶ d ⟶ f)
~~~

所读回译　演算 D 可证「由 a、b、c、d、e 得 f 时，后三个位置可以改排成 c、e、d，前两项保留」。

R01-046　一致　D 所证保留 a、b、c 的位置，只把末两项由 d、e 改作 e、d，结论仍为 f。

R10-014　一致　原来的 a、b、c 保持原位，d 与 e 对调，所得仍为 f，正是中文所列的新次序。

现行回译　由 a、b、c、d、e 得 f 时，前三个位置照旧，后两项可改排成 e、d。

**[2115](notes/entries/08-Frege.md#2115)**

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ (e ⟶ a) ⟶ b ⟶ c ⟶ e ⟶ d)
~~~

所读回译　演算 D 可证「若 a、b、c 可得 d，且 e 可得 a，那么 b、c、e 可得 d」。

R01-001　一致　D 中先给三项推出 d 的条件，再用 e 补足 a，余下前提依次是 b、c、e。

R12-108　一致　第二条规则以 e 提供首条所需的 a，改排为 b、c、e 三项后仍得 d。

现行回译　若由 a、b、c 可得 d，且由 e 可得 a，那么由 b、c、e 可得 d。

**[2116](notes/entries/08-Frege.md#2116)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ a ⟶ c ⟶ b)
~~~

所读回译　演算 D 可证「若由 a 得 b，可在 a 之后再给 c 而仍得 b」。

R02-048　一致　增添 c 的位置在 a 之后，原来由 a 推出的 b 仍是结论。

R12-009　一致　已有 a 推出 b 的条件句后，先给 a 再添 c，所得依旧是 b。

现行回译　若由 a 得 b，可在 a 之后再给 c 而仍得 b。

**[2117](notes/entries/08-Frege.md#2117)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ b ⟶ d ⟶ c)
~~~

所读回译　演算 D 可证「若由 a、b 得 c，可再给 d 而仍得 c」。

R06-022　一致　由 a、b 足以给出 c 时，依原次序给 a、b 后再加 d，所得仍为 c。

R07-088　一致　原有 a、b 的次序不变，附加 d 放在 b 之后，最后仍是 c。

现行回译　若由 a、b 得 c，可再给 d 而仍得 c。

**[2118](notes/entries/08-Frege.md#2118)**

~~~text
∀(a, b : Prop) . D(a ⟶ b ⟶ b)
~~~

所读回译　演算 D 可证「给出 a 以后，只要 b 就有 b」。

R05-102　一致　D 中 a 在前、b 在后，最后所得仍为第二项 b，回译保留了这个次序。

R09-095　一致　D 所证的条件句先接收任意 a，余下只由 b 得出 b，未要求从 a 单独推出 b。

现行回译　给出 a 以后，只要 b 就有 b。

**[2119](notes/entries/08-Frege.md#2119)**

~~~text
∀(a : Prop) . D(a ⟶ a)
~~~

所读回译　演算 D 可证「若 a 则 a」。

R01-027　一致　D 所证为任意命题 a 作前件时仍推出同一个 a。

R11-058　一致　条件与结论为同一命题 a，所说可证性作用于整个自蕴涵。

现行回译　若 a 则 a。

**[2120](notes/entries/08-Frege.md#2120)**

~~~text
∀(a, b : Prop) . D((a ⟶ b) ⟶ ¬b ⟶ ¬a)
~~~

所读回译　演算 D 可证「由 a 足以得 b，用非 b 可得非 a」。

R05-008　一致　从 a 蕴涵 b 和非 b 推出非 a，两个否定所及的命题及推演方向均正确。

R09-016　一致　从 a 蕴涵 b 转到非 b 蕴涵非 a，否定分别落在原后件和原前件上。

现行回译　若由 a 足以得 b，用非 b 可得非 a。

**[2121](notes/entries/08-Frege.md#2121)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ ¬c ⟶ ¬b)
~~~

所读回译　演算 D 可证「若由 a、b 可得 c，则给出 a 和非 c 便得非 b」。

R02-098　一致　保留 a 的条件下用非 c 反推非 b，两处否定的对象和次序均吻合。

R09-009　一致　原推导取 a、b 以得 c，D 所证的新推导保持 a，并从非 c 推出非 b。

现行回译　若由 a、b 可得 c，则给出 a 和非 c 便得非 b。

**[2122](notes/entries/08-Frege.md#2122)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ b ⟶ ¬c ⟶ ¬a)
~~~

所读回译　演算 D 可证「若由 a、b 可得 c，则给出 b 和非 c 便得非 a」。

R06-093　一致　已知 a 和 b 足以得 c，保留 b 而给出非 c，推出的是非 a。

R07-044　一致　固定给出 b 后，若 a 成立便有 c，故再给非 c 所排除的是 a。

现行回译　若由 a、b 可得 c，则给出 b 和非 c 便得非 a。

**[2123](notes/entries/08-Frege.md#2123)**

~~~text
∀(a : Prop) . D(¬(¬a) ⟶ a)
~~~

所读回译　演算 D 可证「由非非 a 得 a」。

R04-003　一致　否定嵌套两次，D 所证的方向是从非非 a 消去两层否定得到 a。

R12-047　一致　演算 D 消去命题 a 外的双重否定，由非非 a 直接推出 a。

现行回译　由非非 a 得 a。

**[2124](notes/entries/08-Frege.md#2124)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ ¬(¬c)) ⟶ a ⟶ b ⟶ c)
~~~

所读回译　演算 D 可证「凡依次给 a、b 可得非非 c 的，依次给 a、b 也可得 c」。

R05-049　一致　条件和结论都按 a 再 b 的次序取前提，D 消去的是 c 前的两重否定。

R10-067　一致　保持先 a 后 b 的两个条件，将它们所得的双重否定化为 c，符合整个条件句。

现行回译　若由 a、b 可得非非 c，则凭 a、b 可得 c。

**[2125](notes/entries/08-Frege.md#2125)**

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ ¬b ⟶ a)
~~~

所读回译　演算 D 可证「若非 a 足以得 b，则由非 b 得 a」。

R03-038　一致　第一项假定非 a 推出 b，第二项给非 b，推出的是肯定的 a。

R10-075　一致　从非 a 推 b 的条件给定后，以非 b 排除非 a，最后所得是肯定的 a。

现行回译　若非 a 足以得 b，则由非 b 得 a。

**[2126](notes/entries/08-Frege.md#2126)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ a ⟶ ¬c ⟶ b)
~~~

所读回译　演算 D 可证「若由 a、非 b 可得 c，则由 a、非 c 可得 b」。

R04-069　一致　两侧都保留条件 a，原规则中的非 b 和结论 c 在新规则中分别变为结论 b 和条件非 c。

R09-001　一致　D 中原前提是由 a 和非 b 得 c，推得的条件句保留 a，以非 c 为第二条件，结论为 b。

现行回译　若由 a、非 b 可得 c，则由 a、非 c 可得 b。

**[2127](notes/entries/08-Frege.md#2127)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ ¬c ⟶ a ⟶ b)
~~~

所读回译　演算 D 可证「若由 a、非 b 可得 c，则由非 c、a 可得 b」。

R03-044　一致　在 a 下，非 b 会导出与非 c 冲突的 c，故按先给非 c 再给 a 的次序可得 b。

R08-034　一致　由 a 和非 b 得 c 的规则在先，另给非 c 及 a 得出肯定的 b，两个否定的位置相符。

现行回译　若由 a、非 b 可得 c，则由非 c、a 可得 b。

**[2128](notes/entries/08-Frege.md#2128)**

~~~text
∀(a, b : Prop) . D(a ⟶ ¬a ⟶ b)
~~~

所读回译　演算 D 可证「先给 a，若又给非 a，任一 b 都可得」。

R02-084　一致　先后给出 a 与其否定，结论 b 可为任一命题，无额外限制。

R12-071　一致　给定 a 在先，非 a 在后，由二者得任一 b，中文保留矛盾两项的先后次序。

现行回译　先给 a，若又给非 a，任一 b 都可得。

**[2129](notes/entries/08-Frege.md#2129)**

~~~text
∀(a, b, c : Prop) . D(((¬a ⟶ b) ⟶ c) ⟶ a ⟶ c)
~~~

所读回译　演算 D 可证「若『非 a 则 b』足以给出 c，那么仅有 a 也可得 c」。

R03-066　一致　首项以「非 a 可推出 b」整句为条件得 c，随后只须给 a 便能得 c。

R10-018　一致　“非 a 则 b”整体是推出 c 的充分条件。已有这一前提时，只需再给 a 就能得到 c。

现行回译　若「非 a 则 b」足以给出 c，那么仅有 a 也可得 c。

**[2130](notes/entries/08-Frege.md#2130)**

~~~text
∀(a, b : Prop) . D(¬a ⟶ a ⟶ b)
~~~

所读回译　演算 D 可证「先给非 a，再给 a，仍可推出任意 b」。

R06-096　一致　非 a 在前、a 在后，两个前提合用即可在 D 内得到任意 b。

R09-078　一致　非 a 在先、a 在后，两个条件指向同一命题的相反取值，结论 b 可任取，符合 D 中的次序。

现行回译　先给非 a，再给 a，仍可推出任一 b。

**[2131](notes/entries/08-Frege.md#2131)**

~~~text
∀(a, b : Prop) . D((¬a ⟶ a) ⟶ ¬a ⟶ b)
~~~

所读回译　演算 D 可证「若由非 a 竟能得 a，则一旦给出非 a，便有任意 b」。

R06-059　一致　先假设非 a 足以推出 a，再实际给出非 a，结论才是任意命题 b。

R10-089　一致　“非 a 能得 a”是第一项假设，还要给非 a 本身才导出任意 b，中文保留了这两层。

现行回译　若由非 a 能得 a，则给出非 a 便有任意 b。

**[2132](notes/entries/08-Frege.md#2132)**

~~~text
∀(a, b : Prop) . D(¬a ⟶ (¬b ⟶ b) ⟶ b)
~~~

所读回译　演算 D 可证「给出非 a 后，若非 b 能得 b，即得 b」。

R04-062　一致　给定非 a 后，第二项要求整条从非 b 推 b 的规则，最后得 b，否定的对象各自明确。

R10-013　一致　前置的非 a 保留了下来，第二个条件是从非 b 推出 b，结论才是 b。

现行回译　给出非 a 后，若非 b 能得 b，即得 b。

**[2133](notes/entries/08-Frege.md#2133)**

~~~text
∀(a : Prop) . D(a ⟶ ¬(¬a))
~~~

所读回译　演算 D 可证「由 a 得非非 a」。

R05-067　一致　D 允许从 a 引入双重否定，回译的结论非非 a 和推演方向均吻合。

R07-078　一致　否定连用两次落在后件 a 上，推演方向是由原命题引入双重否定。

现行回译　由 a 得非非 a。

**[2134](notes/entries/08-Frege.md#2134)**

~~~text
∀(a : Prop) . D(¬(¬(a ⟶ a)))
~~~

所读回译　演算 D 可证「『a 则 a』的双重否定」。

R02-041　一致　两个否定依次作用于完整的自蕴涵 a 则 a，正合所述双重否定。

R07-005　一致　两重否定都作用于完整的自蕴涵 a→a，中文的引号界定了相同范围。

现行回译　「若 a 则 a」的双重否定成立。

**[2135](notes/entries/08-Frege.md#2135)**

~~~text
∀(a : Prop) . D((¬a ⟶ a) ⟶ a)
~~~

所读回译　演算 D 可证「若非 a 可得 a，便可得 a」。

R04-079　一致　前提是非 a 足以推出 a 这条规则，D 可从整条规则得到 a，无须另加非 a。

R08-104　一致　最外层结论是 a，所给前提是整条“非 a 推 a”的规则，并未另行假设非 a。

现行回译　若非 a 可得 a，便可得 a。

**[2136](notes/entries/08-Frege.md#2136)**

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ (b ⟶ a) ⟶ a)
~~~

所读回译　演算 D 可证「若非 a 可得 b，又有 b 可得 a，就有 a」。

R01-065　一致　D 的两个前提依次把非 a 引向 b、把 b 引向 a，最后无须额外假定 b 即有 a。

R12-028　一致　先由非 a 引出 b，再由 b 返回 a，结论直接断定 a，两条条件方向均对。

现行回译　若非 a 可得 b，且 b 可得 a，就有 a。

**[2137](notes/entries/08-Frege.md#2137)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ a ⟶ (c ⟶ b) ⟶ b)
~~~

所读回译　演算 D 可证「已知 a 和非 b 可得 c，再给 a 和『c 则 b』，便得 b」。

R02-074　一致　先给出从 a 和非 b 到 c 的规则，再给 a 和由 c 到 b 的规则，最后得肯定的 b。

R07-051　一致　先给 a，假定非 b 就可得 c，再由 c 得 b，故在所给条件下推出 b。

现行回译　若由 a 和非 b 可得 c，那么给出 a 与「c 则 b」即可得 b。

**[2138](notes/entries/08-Frege.md#2138)**

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ (a ⟶ b) ⟶ b)
~~~

所读回译　演算 D 可证「若由非 a 和由 a 都能各自得 b，则有 b」。

R06-014　一致　非 a 推出 b 和 a 推出 b 各列为一个前提，二者合用便可得 b。

R10-063　一致　非 a 与 a 分别足以推出 b，两项条件独立给出，末尾直接断定 b。

现行回译　若由非 a 和由 a 都能各自得 b，则有 b。

**[2139](notes/entries/08-Frege.md#2139)**

~~~text
∀(a, b, c : Prop) . D((¬a ⟶ b) ⟶ (b ⟶ c) ⟶ (a ⟶ c) ⟶ c)
~~~

所读回译　演算 D 可证「若非 a 可得 b，b 可得 c，a 也可得 c，就有 c」。

R03-006　一致　有 a 可直接到 c，无 a 可经 b 到 c，两条分支都给出同一结论 c。

R08-012　一致　非 a 时经 b 得 c，a 时也直接得 c，两支都用来推出无须再假设 a 的结论 c。

现行回译　若非 a 可得 b，b 可得 c，a 也可得 c，就有 c。

**[2140](notes/entries/08-Frege.md#2140)**

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ (c ⟶ d) ⟶ (b ⟶ d) ⟶ a ⟶ d)
~~~

所读回译　演算 D 可证「若 a、非 b 可得 c，又有 c 可得 d 和 b 可得 d，便有 a 可得 d」。

R03-016　一致　在 a 下，非 b 可经 c 到 d，b 也直接到 d，合得以 a 为条件的 d。

R07-031　一致　给定 a，非 b 时经 c 得 d，b 时直接得 d，故由 a 即可推出 d。

现行回译　若由 a、非 b 可得 c，又有由 c 得 d 和由 b 得 d，便有由 a 得 d。

**[2141](notes/entries/08-Frege.md#2141)**

~~~text
∀(a, b, c : Prop) . D((¬a ⟶ b) ⟶ (a ⟶ c) ⟶ (b ⟶ c) ⟶ c)
~~~

所读回译　演算 D 可证「若非 a 可得 b，a 可得 c，b 也可得 c，就有 c」。

R04-001　一致　D 中先设非 a 能推出 b，再设 a、b 各可推出 c，结论正是 c。

R08-062　一致　非 a 得 b 后，规则的次序是 a 得 c、b 得 c，两种情况下的共同结论都是 c。

现行回译　若非 a 可得 b，a 可得 c，b 也可得 c，就有 c。

**[2142](notes/entries/08-Frege.md#2142)**

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (c ⟶ b) ⟶ (¬a ⟶ c) ⟶ b)
~~~

所读回译　演算 D 可证「若 a 可得 b，c 可得 b，且非 a 可得 c，就有 b」。

R02-037　一致　a 和 c 分别足以得到 b，另有非 a 足以得到 c，三项前提合用后的结论为 b。

R12-081　一致　a 可直接推出 b，非 a 经 c 也推出 b，中文完整写出三项蕴涵并断定 b。

现行回译　若 a 可得 b，c 可得 b，且非 a 可得 c，就有 b。

**[2143](notes/entries/08-Frege.md#2143)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(x = y ⟶ P(x) ⟶ P(y))
~~~

所读回译　演算 D 可证「若 x＝y，便可由 P(x) 推出 P(y)」。

R04-066　一致　在 D 中沿 x 等于 y 的方向替换，前后谓词 P 不变，只把自变量从 x 换为 y。

R12-066　一致　以 x＝y 为首个前件，次给 P(x) 后推出 P(y)，替换的方向和给定顺序相符。

现行回译　若 x＝y，便可由 P(x) 推出 P(y)。

**[2144](notes/entries/08-Frege.md#2144)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(P(x) ⟶ x = y ⟶ P(y))
~~~

所读回译　演算 D 可证「先有 P(x)，再给 x＝y，就有 P(y)」。

R03-008　一致　D 中先给 P(x)，再按 x＝y 把同一谓词移到 y，结论为 P(y)。

R09-079　一致　这里先给 P(x) 再补 x＝y，D 所证将同一谓词转给 y，两个条件的位置与中文相合。

现行回译　先有 P(x)，再给 x＝y，就有 P(y)。

**[2145](notes/entries/08-Frege.md#2145)**

~~~text
∀(A : 𝒰) (x : A) . D(x = x)
~~~

所读回译　演算 D 可证「x 等于 x 自身」。

R06-013　一致　任取类型中的 x，演算 D 所证的是同一个 x 与自身相等。

R11-033　一致　D 内所证是任意对象与自身相等，等号两端都取同一个 x。

现行回译　x 与自身同一。

**[2146](notes/entries/08-Frege.md#2146)**

~~~text
∀(A : 𝒰) (x, y : A) . D(x = y ⟶ y = x)
~~~

所读回译　演算 D 可证「由 x＝y 得 y＝x」。

R06-073　一致　D 证明等号可交换两端，原式 x＝y 给出后推得 y＝x。

R07-035　一致　前件等式以 x 在左，结论以 y 在左，中文保留了对称推演的方向。

现行回译　由 x＝y 得 y＝x。

**[2147](notes/entries/08-Frege.md#2147)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D((y = x ⟶ P(y) ⟶ P(x)) ⟶ x = y ⟶ P(y) ⟶ P(x))
~~~

所读回译　演算 D 可证「若由 y＝x 能把 P(y) 换作 P(x)，那么以 x＝y 作根据也可由 P(y) 得 P(x)」。

R06-048　一致　前件用 y＝x 将 P(y) 换为 P(x)，后件仅倒置等号，性质的替换方向保持不变。

R10-020　一致　前后两次都从 P(y) 换到 P(x)，唯一变动是依据的等式由 y＝x 改为 x＝y。

现行回译　若由 y＝x 能把 P(y) 换作 P(x)，那么以 x＝y 作根据也可由 P(y) 得 P(x)。

**[2148](notes/entries/08-Frege.md#2148)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(x = y ⟶ P(y) ⟶ P(x))
~~~

所读回译　演算 D 可证「由 x＝y 和 P(y) 可得 P(x)」。

R02-011　一致　等号两端及代换方向相合，先给 y 有 P，再得 x 有 P。

R08-026　一致　等式写作 x＝y，性质从右项 y 移到左项 x，中文保留了这一替换方向。

现行回译　由 x＝y 和 P(y) 可得 P(x)。

**[2149](notes/entries/08-Frege.md#2149)**

~~~text
∀(A : 𝒰) (P : A → Prop) (x : A) . D((∀(t : A) . P(t)) ⟶ P(x))
~~~

所读回译　演算 D 可证「由所有 t 都有 P，推出指定 x 有 P」。

R06-106　一致　演算的前提是所有对象有 P，指定 x 属于同一类型，故可取出 P(x)。

R08-037　一致　由全域每一项都具备 P 得到指定对象 x 也具备 P，正合全称实例化。

现行回译　由所有 t 都有 P，推出指定 x 有 P。

**[2150](notes/entries/08-Frege.md#2150)**

~~~text
∀(A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ ¬P(x) ⟶ ¬(∀(t : A) . Q(t) ⟶ P(t)))
~~~

所读回译　演算 D 可证「若 x 有 Q 却没有 P，就能否定『凡有 Q 都有 P』」。

R04-026　一致　Q 成立和 P 不成立都落在同一 x 上，所否定的是从任意对象的 Q 推到其 P 的全称命题。

R12-024　一致　同一 x 兼有 Q 和非 P，足以否定全称的 Q 推 P，中文的否定范围正确。

现行回译　若 x 有 Q 却没有 P，就能否定「凡有 Q 都有 P」。

**[2151](notes/entries/08-Frege.md#2151)**

~~~text
∀(A : 𝒰) (x : A) (P, Q, T : A → Prop) . D((∀(t : A) . T(t) ⟶ Q(t) ⟶ P(t)) ⟶ Q(x) ⟶ T(x) ⟶ P(x))
~~~

所读回译　演算 D 可证「若任一 t 有 T 再有 Q 就有 P，则依次给 Q(x)、T(x) 可得 P(x)」。

R02-029　一致　全称前提先列 T 再列 Q，实例处倒过来先给 Q(x) 再给 T(x)，结论仍为 P(x)。

R08-002　一致　全称规则先取 T 再取 Q，代入 x 后可改按 Q(x)、T(x) 的顺序给出前提，结论仍为 P(x)。

现行回译　若任一 t 有 T 再有 Q 就有 P，则依次给 Q(x)、T(x) 可得 P(x)。

**[2152](notes/entries/08-Frege.md#2152)**

~~~text
∀(a : Prop) (A : 𝒰) (x : A) (P : A → Prop) . D((P(x) ⟶ a) ⟶ (∀(t : A) . P(t)) ⟶ a)
~~~

所读回译　演算 D 可证「若由 P(x) 足以得 a，则从凡物都满足 P 也能得 a」。

R03-010　一致　已有从 P(x) 到 a 的推断，全称前提在指定的 x 上给出 P(x)，故仍得 a。

R09-040　一致　若指定的 P(x) 足以推出 a，凡物有 P 提供了这个实例，因而在 D 内也足以推出 a。

现行回译　若由 P(x) 足以得 a，则从凡物都满足 P 也能得 a。

**[2153](notes/entries/08-Frege.md#2153)**

~~~text
∀(A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ P(x))
~~~

所读回译　演算 D 可证「由 Q(x) 以及凡 Q 都是 P 可得 P(x)」。

R01-003　一致　D 中把全称条件实例化到已有 Q 的同一 x，结论恰为 P(x)。

R10-099　一致　凡 Q 皆 P 对所有 t 成立，取 t 为已经具有 Q 的 x，所得正是 P(x)。

现行回译　由 Q(x) 以及凡 Q 都是 P 可得 P(x)。

**[2154](notes/entries/08-Frege.md#2154)**

~~~text
∀(a : Prop) (A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ a ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ P(x))
~~~

所读回译　演算 D 可证「给 Q(x) 后再添任一 a，仍能由凡 Q 是 P 得 P(x)」。

R06-033　一致　先有 Q(x)，添加任意命题 a 后，再由全称的 Q 到 P 推出 P(x)。

R12-040　一致　Q(x) 与全称 Q 推 P 之间插入任一命题 a，结论仍为此 x 的 P。

现行回译　给 Q(x) 后再添任一 a，仍能由凡 Q 是 P 得 P(x)。

**[2155](notes/entries/08-Frege.md#2155)**

~~~text
∀(A : 𝒰) (x, y : A) (P, Q, T : A → Prop) . D((T(y) ⟶ Q(x)) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ T(y) ⟶ P(x))
~~~

所读回译　演算 D 可证「若 T(y) 可得 Q(x)，凡 Q 又都是 P，则由 T(y) 得 P(x)」。

R04-087　一致　首项从 y 上的 T 转到 x 上的 Q，通则再作用于 x，故起点为 T(y)、终点为 P(x)。

R10-003　一致　先由 T(y) 取得 Q(x)，再把凡 Q 皆 P 用于 x，结论仍以 T(y) 为条件。

现行回译　若 T(y) 可得 Q(x)，凡 Q 又都是 P，则由 T(y) 得 P(x)。

**[2156](notes/entries/08-Frege.md#2156)**

~~~text
∀(A : 𝒰) (x : A) (P, Q, T : A → Prop) . D((∀(t : A) . T(t) ⟶ Q(t)) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ T(x) ⟶ P(x))
~~~

所读回译　演算 D 可证「若凡 T 都是 Q，凡 Q 都是 P，则给 T(x) 可得 P(x)」。

R06-077　一致　全称的 T 到 Q、Q 到 P 先后作用于同一 x，最后只需 T(x) 就能给出 P(x)。

R09-050　一致　两条全称条件依次从 T 到 Q、从 Q 到 P，末步对指定 x 使用 T(x)，结论限于 P(x)。

现行回译　若凡 T 都是 Q，凡 Q 都是 P，则给 T(x) 可得 P(x)。

**[2157](notes/entries/08-Frege.md#2157)**

~~~text
∀(A : 𝒰) (P, Q, T : A → Prop) . D((∀(t : A) . Q(t) ⟶ P(t)) ⟶ (∀(t : A) . T(t) ⟶ Q(t)) ⟶ (∀(t : A) . T(t) ⟶ P(t)))
~~~

所读回译　演算 D 可证「若凡 Q 都是 P，凡 T 都是 Q，则凡 T 都是 P」。

R06-021　一致　两条全称蕴涵依次是 Q 到 P、T 到 Q，结论也对所有对象给出 T 到 P。

R09-047　一致　第一条从 Q 到 P，第二条从 T 到 Q，合用后对每一个 T 同样推出 P，未缩成单个实例。

现行回译　若凡 Q 都是 P，凡 T 都是 Q，则凡 T 都是 P。

**[2158](notes/entries/08-Frege.md#2158)**

~~~text
∀(a, b : Prop) (A : 𝒰) (x : A) (P : A → Prop) . D((a ⟶ b ⟶ (∀(t : A) . P(t))) ⟶ a ⟶ b ⟶ P(x))
~~~

所读回译　演算 D 可证「若给 a、b 可得一切 t 都有 P，那么给 a、b 可得 P(x)」。

R04-025　一致　前提说给出 a、b 足以取得全称判断，结论沿用这两项，并将任意 t 落实为指定的 x。

R11-046　一致　两层条件句都依次给 a、b，前者推出全称 P，后者改为推出同一 P 在指定 x 上成立。

现行回译　若给 a、b 可得一切 t 都有 P，那么给 a、b 可得 P(x)。

**[2159](notes/entries/08-Frege.md#2159)**

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . D((∀(t : A) . P(t) ⟶ Y(R, t, P)) = H(R, P))
~~~

所读回译　演算 D 可证「『每个 t 若有 P 则 Y(t,P)』与 H(P) 内容同一」。

R03-039　一致　等号左边完整展开了 H，中文用内容同一表达等号，保留了对所有 t 的约束。

R10-042　一致　等号连接的是对所有 t 的条件与 H(P) 两个完整命题，“内容同一”准确表达这一层等同。

现行回译　「每个 t 若有 P 则 Y(t,P)」与 H(P) 内容同一。

**[2160](notes/entries/08-Frege.md#2160)**

~~~text
∀(A : 𝒰) (x : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ Y(R, x, P))
~~~

所读回译　演算 D 可证「若 H(P)，则由 P(x) 得 Y(x,P)」。

R06-060　一致　H 表示 P 沿 R 遗传，由 x 有 P 可得它的每个直接结果都有 P，即 Y(x,P)。

R12-068　一致　H 表示 P 沿 R 遗传，由起点 x 有 P 推出其每一直接结果有 P，正合 Y(x,P)。

现行回译　若 H(P)，由 P(x) 即得 Y(x,P)。

**[2161](notes/entries/08-Frege.md#2161)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((Y(R, x, P) ⟶ R(x, y) ⟶ P(y)) ⟶ H(R, P) ⟶ P(x) ⟶ R(x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「若能从 Y(x,P)、Rxy 得 P(y)，那么有 H(P)、P(x)、Rxy 就足以得到 P(y)」。

R01-018　一致　首先假定由 Y 和 Rxy 可得 P(y)，再把 Y 换成 H 与 P(x) 两项前提，Rxy 和结论保留。

R10-023　一致　假设用 Y(x,P) 和 Rxy 能得 P(y)，后段以 H(P) 和 P(x) 取得所需条件，Rxy 未被省去。

现行回译　若能从 Y(x,P)、Rxy 得 P(y)，那么有 H(P)、P(x)、Rxy 就能得到 P(y)。

**[2162](notes/entries/08-Frege.md#2162)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ R(x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「从 H(P)、P(x) 和 Rxy 得 P(y)」。

R05-098　一致　H(P) 表明 P 沿 R 遗传，另给起点的 P(x) 及一步 Rxy，D 推出终点的 P(y)。

R08-068　一致　H(P) 在前，P(x) 其次，最后给出 R 的直接一步 Rxy，从而推出 P(y)。

现行回译　从 H(P)、P(x) 和 Rxy 得 P(y)。

**[2163](notes/entries/08-Frege.md#2163)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((H(R, P) ⟶ P(x)) ⟶ H(R, P) ⟶ R(x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「若 H(P) 足保 P(x)，给 H(P) 及 Rxy 后可得 P(y)」。

R01-097　一致　D 中以 H 足以保证 P(x) 为先决条件，随后两个前件是 H 本身及直接关系 Rxy，结论落在 y 上。

R08-023　一致　首个假设是 H(P) 足以推出 P(x)，随后另给 H(P) 本身及从 x 到 y 的一步，才得 P(y)。

现行回译　若 H(P) 足以推出 P(x)，则给 H(P) 及 Rxy 即得 P(y)。

**[2164](notes/entries/08-Frege.md#2164)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(P(x) ⟶ H(R, P) ⟶ R(x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「给 P(x)、H(P)、Rxy 可得 P(y)」。

R03-032　一致　先给起点具 P，再给遗传性和从 x 到 y 的一步，终点具 P 正是所得。

R11-056　一致　D 内依次给出起点性质、遗传性与直接一步 Rxy，最后断定终点具有该性质。

现行回译　给 P(x)、H(P)、Rxy 可得 P(y)。

**[2165](notes/entries/08-Frege.md#2165)**

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . D((∀(t : A) . P(t) ⟶ Y(R, t, P)) ⟶ H(R, P))
~~~

所读回译　演算 D 可证「若每个 t 有 P 时其所有直接结果都有 P，则 H(P)」。

R03-001　一致　Y 把所有由 t 经 R 一步可到的对象都纳入 P，整项条件正用来推出 H。

R07-012　一致　Y(t,P) 要求 t 的每个直接结果有 P，对一切有 P 的 t 均如此正是 H(P)。

现行回译　若每个 t 有 P 时其所有直接结果都有 P，则 H(P)。

**[2166](notes/entries/08-Frege.md#2166)**

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y)) = S(R, x, y))
~~~

所读回译　演算 D 可证「『每个 P，若 H(P) 且 Y(x,P) 则 P(y)』与 Sxy 内容同一」。

R01-006　一致　等号左边对所有 P 先取遗传性和 x 的直接结果条件，再断定 P(y)，与右边 Sxy 内容同一。

R12-107　一致　对每个 P，以沿 R 遗传和 x 的直接结果都有 P 为条件推出 P(y)，正是 Sxy 的定义。

现行回译　「对每个 P，若 H(P) 且 Y(x,P) 则 P(y)」与 Sxy 内容同一。

**[2167](notes/entries/08-Frege.md#2167)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ H(R, P) ⟶ Y(R, x, P) ⟶ P(y))
~~~

所读回译　演算 D 可证「从 Sxy、H(P)、Y(x,P) 得 P(y)」。

R02-010　一致　S 的两端是 x、y，Y 从 x 出发，三项前提合用后所得确是 y 有 P。

R07-081　一致　展开 Sxy 后取给定的 P，再依次应用遗传性和 x 的所有直接结果均有 P，便取得 P(y)。

现行回译　从 Sxy、H(P)、Y(x,P) 得 P(y)。

**[2168](notes/entries/08-Frege.md#2168)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ Y(R, x, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「从 H(P)、Y(x,P)、Sxy 得 P(y)」。

R03-079　一致　在 Sxy 中取给定的 P，用遗传性与 x 的直接结果都具 P 两项，正好得出 P(y)。

R08-001　一致　H、Y、S 共用关系 R，依次以 P 的遗传性、x 的直接后项有 P、y 跟随 x 推出 P(y)。

现行回译　从 H(P)、Y(x,P)、Sxy 得 P(y)。

**[2169](notes/entries/08-Frege.md#2169)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((H(R, P) ⟶ Y(R, x, P)) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「若由 H(P) 可得 Y(x,P)，那么给 H(P) 和 Sxy 即得 P(y)」。

R01-063　一致　D 中先以 H 推出 Y 为条件，再给同一个 H 和 Sxy，结论为 P(y)。

R09-027　一致　由 H 可得 Y 是第一条件，随后又给出 H 本身和 Sxy。D 在这三项之下推出 P(y)。

现行回译　若由 H(P) 可得 Y(x,P)，那么给 H(P) 和 Sxy 即得 P(y)。

**[2170](notes/entries/08-Frege.md#2170)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((P(x) ⟶ H(R, P) ⟶ Y(R, x, P)) ⟶ P(x) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「若 P(x) 和 H(P) 足以取得 Y(x,P)，则由 P(x)、H(P)、Sxy 得 P(y)」。

R05-004　一致　先假定能从 P(x)、H(P) 得到 Y(x,P)，再将 Sxy 加到这两项之后，D 中的结论为 P(y)。

R07-089　一致　首个条件从 P(x)、H(P) 给出 Y(x,P)，结论再配合 Sxy 将 P 传至 y。

现行回译　若 P(x) 和 H(P) 足以取得 Y(x,P)，则由 P(x)、H(P)、Sxy 得 P(y)。

**[2171](notes/entries/08-Frege.md#2171)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(P(x) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「从 P(x)、H(P)、Sxy 得 P(y)」。

R02-042　一致　以 x 有 P 起头，同一关系下用 H 和从 x 到 y 的 S，推出 y 有 P。

R08-046　一致　以 P(x) 起步，在 P 沿 R 遗传且 y 跟随 x 时得到 P(y)，这里用的是跟随关系 S。

现行回译　从 P(x)、H(P)、Sxy 得 P(y)。

**[2172](notes/entries/08-Frege.md#2172)**

~~~text
∀(a : Prop) (A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((a ⟶ P(x)) ⟶ H(R, P) ⟶ a ⟶ S(R, x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「若 a 足以给出 P(x)，那么有 H(P)、a 和 Sxy 就有 P(y)」。

R02-075　一致　首项以 a 推出 x 有 P，另给遗传性、a 本身和 y 跟随 x，结论为 y 有 P。

R10-053　一致　先有 a→P(x)，再给遗传条件 H(P)、a 和从 x 到 y 的 S，最后得到的是 P(y)。

现行回译　若 a 足以推出 P(x)，那么有 H(P)、a 和 Sxy 就有 P(y)。

**[2173](notes/entries/08-Frege.md#2173)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ S(R, x, y) ⟶ P(y))
~~~

所读回译　演算 D 可证「若 H(P)、P(x)、Sxy，则 P(y)」。

R05-083　一致　在 D 内由 H(P)、P(x) 和从 x 到 y 的跟随关系 Sxy 推出 P(y)，三项条件顺次对应。

R08-060　一致　先给 P 的遗传性，再给 P(x) 和跟随关系 Sxy，结论是 y 也具有性质 P。

现行回译　若 H(P)、P(x)、Sxy，则 P(y)。

**[2174](notes/entries/08-Frege.md#2174)**

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ P(y))
~~~

所读回译　演算 D 可证「若 Sxy、Y(x,P)、H(P)，则 P(y)」。

R04-084　一致　顺次给出 y 跟随 x、x 的全部直接结果有 P、P 沿关系遗传，D 中即可断定 P(y)。

R08-102　一致　先给 Sxy，再给 Y(x,P) 和 H(P)，正好能使跟随 x 的 y 具备性质 P。

现行回译　若 Sxy、Y(x,P)、H(P)，则 P(y)。

**[2175](notes/entries/08-Frege.md#2175)**

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(((H(R, P) ⟶ P(y)) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z)) ⟶ S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z))
~~~

所读回译　演算 D 可证「若由『H(P) 则 P(y)』、H(P) 及 Ryz 可得 P(z)，则由 Sxy、Y(x,P)、H(P) 及 Ryz 也可得 P(z)」。

R02-035　一致　第一条规则以整个 H(P) 推出 P(y) 的条件句为前提，后段改用 Sxy 和 Y，仍保留 H 与 Ryz。

R10-009　一致　首个假设把“H(P) 则 P(y)”整体作为条件，后段换用 Sxy 和 Y(x,P)，仍保留 H(P) 与 Ryz。

现行回译　若由「H(P) 则 P(y)」、H(P) 及 Ryz 可得 P(z)，则由 Sxy、Y(x,P)、H(P) 及 Ryz 也可得 P(z)。

**[2176](notes/entries/08-Frege.md#2176)**

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z))
~~~

所读回译　演算 D 可证「由 Sxy、Y(x,P)、H(P)、Ryz 可得 P(z)」。

R06-005　一致　D 内的四项前提依次为 Sxy、Y(x,P)、H(P)、Ryz，末项确为 P(z)。

R11-108　一致　先以 Sxy、Y(x,P)、H(P) 得 P(y)，再用最后的 Ryz 推到 z，四项条件的次序与终点吻合。

现行回译　由 Sxy、Y(x,P)、H(P)、Ryz 可得 P(z)。

**[2177](notes/entries/08-Frege.md#2177)**

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(R(y, z) ⟶ S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ P(z))
~~~

所读回译　演算 D 可证「由 Ryz、Sxy、Y(x,P)、H(P) 可得 P(z)」。

R03-012　一致　前两项接起 x、y、z，后两项约束同一 P，结论落在 z 上。

R08-071　一致　先列 Ryz 和 Sxy，再列 x 的直接后项有 P 及遗传性，所得性质落在 z 上。

现行回译　由 Ryz、Sxy、Y(x,P)、H(P) 可得 P(z)。

**[2178](notes/entries/08-Frege.md#2178)**

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y)) ⟶ S(R, x, y))
~~~

所读回译　演算 D 可证「若任一 P 在 H(P)、Y(x,P) 下给出 P(y)，就有 Sxy」。

R04-004　一致　全称量词管到整个 H、Y 推出 P(y) 的条件句，再由这一全称前提推出 Sxy。

R07-043　一致　先对任一 P 按 H(P)、Y(x,P) 的顺序导出 P(y)，整个全称条件就是 Sxy 的定义。

现行回译　若对每一 P，由 H(P)、Y(x,P) 可得 P(y)，就有 Sxy。

**[2179](notes/entries/08-Frege.md#2179)**

~~~text
∀(a : Prop) (A : 𝒰) (x, y : A) (R : A → A → Prop) . D((a ⟶ (∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y))) ⟶ a ⟶ S(R, x, y))
~~~

所读回译　演算 D 可证「若 a 足以保证上述遍及一切 P 的条件，则 a 足以得到 Sxy」。

R01-017　存疑　“上述”缺少明确所指。S 的定义提供一种读法，单凭中文无法判定所指是否包含 H(P)、Y(x,P) 及 P(y)。

R10-062　一致　Sxy 的定义恰为对每个 P 从 H(P)、Y(x,P) 得 P(y)。把这一整项收成 Sxy 时，条件 a 原样保留。

现行回译　若 a 足以使每一性质 P 在 H(P)、Y(x,P) 两条件下都有 P(y)，则 a 足以得到 Sxy。

**[2180](notes/entries/08-Frege.md#2180)**

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(R(x, y) ⟶ S(R, x, y))
~~~

所读回译　演算 D 可证「从 Rxy 即可得 Sxy」。

R01-103　一致　演算 D 中从直接关系 R 到跟随关系 S，起点 x 与终点 y 均维持原方向。

R12-018　一致　从 x 到 y 的一步 R 关系足以推出同方向的跟随关系 S，中文未要求逆向。

现行回译　从 Rxy 即可得 Sxy。

**[2181](notes/entries/08-Frege.md#2181)**

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(x = z ⟶ R(x, y) ⟶ S(R, z, y))
~~~

所读回译　演算 D 可证「由 x＝z 及 Rxy 得 Szy」。

R04-058　一致　x 与 z 相等，故以 x 为起点的 Rxy 可换起点得到 z 到 y 的跟随式 Szy。

R12-014　一致　等式替换 Rxy 的起点 x 为 z，终点 y 不变，所得是 y 跟随 z。

现行回译　由 x＝z 及 Rxy 得 Szy。

**[2182](notes/entries/08-Frege.md#2182)**

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . Y(R, x, P) ⟶ H(R, P) ⟶ P(y)) ⟶ S(R, x, y))
~~~

所读回译　演算 D 可证「若对每个 P 由 Y(x,P)、H(P) 能得 P(y)，则有 Sxy」。

R01-064　一致　每个 P 下均按 Y 在先、H 在后推出 P(y)，这个全称条件整体是 D 中取得 Sxy 的前件。

R08-054　一致　先对每个 P 按 Y、H 的顺序给出推出 P(y) 的条件，再据整个全称式得到 Sxy。

现行回译　若对每个 P 由 Y(x,P)、H(P) 能得 P(y)，则有 Sxy。

**[2183](notes/entries/08-Frege.md#2183)**

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D((R(y, z) ⟶ S(R, x, y) ⟶ (∀(P : A → Prop) . Y(R, x, P) ⟶ H(R, P) ⟶ P(z))) ⟶ R(y, z) ⟶ S(R, x, y) ⟶ S(R, x, z))
~~~

所读回译　演算 D 可证「若由 Ryz、Sxy 能证每个 P 在 Y(x,P)、H(P) 下都有 P(z)，则由 Ryz、Sxy 便有 Sxz」。

R05-053　一致　条件中的每个 P 都依次受 Y(x,P)、H(P) 约束，后半重新给出 Ryz、Sxy，结论改写成 Sxz。

R07-013　一致　假设对每个 P 先用 Y(x,P) 再用 H(P) 得 P(z)，结论仍以 Ryz 和 Sxy 为前件。

现行回译　若由 Ryz、Sxy 能证每个 P 在 Y(x,P)、H(P) 下都有 P(z)，则由 Ryz、Sxy 便有 Sxz。

**[2184](notes/entries/08-Frege.md#2184)**

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(R(y, z) ⟶ S(R, x, y) ⟶ S(R, x, z))
~~~

所读回译　演算 D 可证「给 Ryz、Sxy 就有 Sxz」。

R03-011　一致　R 的一步从 y 到 z，S 的起点保持为 x，合用 Sxy 后所得正是 Sxz。

R08-055　一致　前提顺序为先 Ryz 后 Sxy，结论 Sxz 保留跟随的起点 x 并把终点推进到 z。

现行回译　给 Ryz、Sxy 就有 Sxz。

**[2185](notes/entries/08-Frege.md#2185)**

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(H(R, S(R, x)))
~~~

所读回译　演算 D 可证「固定 x，性质『跟随 x』本身沿 R 遗传」。

R01-100　一致　固定 x，S(x,·) 表示跟随 x 的性质，外层 H 断定该性质沿 R 遗传，中文也指明了演算 D。

R08-031　一致　S 固定第一项 x 后是关于跟随者的性质，外层 H 断言该性质沿同一关系 R 遗传。

现行回译　固定 x，性质「跟随 x」沿 R 遗传。

**[2186](notes/entries/08-Frege.md#2186)**

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(S(R, x, y) ⟶ S(R, y, z) ⟶ S(R, x, z))
~~~

所读回译　演算 D 可证「若 y 跟随 x，z 跟随 y，便有 z 跟随 x」。

R06-086　一致　两段跟随的中间项都是 y，从 x 到 y 再到 z，结论是从 x 到 z 的跟随。

R10-030　一致　Sxy 与 Syz 在 y 处相接，沿同一关系得 Sxz，即 z 跟随 x。

现行回译　若 y 跟随 x，z 跟随 y，便有 z 跟随 x。

**[2187](notes/entries/08-Frege.md#2187)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((¬S(R, x, z) ⟶ z = x) = W(R, x, z))
~~~

所读回译　演算 D 可证「『若 z 没有跟随 x，则 z＝x』与 Wxz 内容同一」。

R03-041　一致　Sxz 指 z 跟随 x，否定它后推出 z＝x 的整句正是 Wxz 的定义。

R11-002　一致　W 的定义正是由非 Sxz 推出 z＝x，D 内等号连接的是这整个条件句和 Wxz。

现行回译　「若 z 没有跟随 x，则 z＝x」与 Wxz 内容同一。

**[2188](notes/entries/08-Frege.md#2188)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ ¬S(R, x, z) ⟶ z = x)
~~~

所读回译　演算 D 可证「由 Wxz 和非 Sxz 得 z＝x」。

R01-076　一致　D 中 Wxz 和非 Sxz 共同给出 z＝x，非跟随的方向与最后等式两端都对应。

R10-104　一致　Wxz 展开为非 Sxz 时 z＝x，给定的第二项正好是此前件，等号两端顺序相符。

现行回译　由 Wxz 和非 Sxz 得 z＝x。

**[2189](notes/entries/08-Frege.md#2189)**

~~~text
∀(A : 𝒰) (x, z, v : A) (R : A → A → Prop) . D((z = x ⟶ R(z, v) ⟶ S(R, x, v)) ⟶ (S(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v)) ⟶ W(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v))
~~~

所读回译　演算 D 可证「若在 z＝x 和 Sxz 两种前提下，给 Rzv 均可得 Sxv，则由 Wxz、Rzv 就有 Sxv」。

R01-106　一致　z＝x 与 Sxz 分别配合相同的 Rzv 得 Sxv，D 中再由 Wxz 与该直接关系推出同一结论。

R09-080　一致　两个分支分别假设 z＝x 和 Sxz，都由 Rzv 得 Sxv。最后只需 Wxz 和 Rzv 即得同一结论。

现行回译　若在 z＝x 和 Sxz 两种前提下，给 Rzv 均可得 Sxv，则由 Wxz、Rzv 就有 Sxv。

**[2190](notes/entries/08-Frege.md#2190)**

~~~text
∀(A : 𝒰) (x, z, v : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v))
~~~

所读回译　演算 D 可证「从 Wxz、Rzv 得 Sxv」。

R06-019　一致　W 从 x 到 z，接上从 z 到 v 的直接关系 R，所得是从 x 到 v 的 S。

R07-045　一致　前一关系从 x 到 z，接上 z 到 v 的直接联系，得到的是从 x 到 v 的 S。

现行回译　从 Wxz、Rzv 得 Sxv。

**[2191](notes/entries/08-Frege.md#2191)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((z = x ⟶ x = z) ⟶ W(R, x, z) ⟶ ¬S(R, x, z) ⟶ x = z)
~~~

所读回译　演算 D 可证「若可由 z＝x 得 x＝z，那么给 Wxz 和非 Sxz 就有 x＝z」。

R05-054　一致　初始条件将 z＝x 转为 x＝z，随后从 Wxz 和非 Sxz 得出的等式正按这一转换方向排列。

R08-077　一致　先假定能把 z＝x 换向，Wxz 配合非 Sxz 给出 z＝x，最后得到 x＝z。

现行回译　若可由 z＝x 得 x＝z，那么给 Wxz 和非 Sxz 就有 x＝z。

**[2192](notes/entries/08-Frege.md#2192)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ ¬S(R, x, z) ⟶ x = z)
~~~

所读回译　演算 D 可证「由 Wxz 和非 Sxz 得 x＝z」。

R05-010　一致　在 Wxz 之外还给出非 Sxz，D 中推出的等式确实按 x 在左、z 在右书写。

R12-089　一致　W(x,z) 配合不跟随给出 z＝x，利用等号对称便有中文所写的 x＝z。

现行回译　由 Wxz 和非 Sxz 得 x＝z。

**[2193](notes/entries/08-Frege.md#2193)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((¬S(R, x, z) ⟶ z = x) ⟶ W(R, x, z))
~~~

所读回译　演算 D 可证「若由非 Sxz 可得 z＝x，就有 Wxz」。

R05-015　一致　Wxz 的定义恰为非 Sxz 蕴涵 z＝x，回译准确写出了从定义条件到 Wxz 的方向。

R09-061　一致　非 Sxz 足以推出 z＝x 这一整个条件句是前件，由它引入 Wxz，符合 W 的定义和等式方向。

现行回译　若由非 Sxz 可得 z＝x，就有 Wxz。

**[2194](notes/entries/08-Frege.md#2194)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(S(R, x, z) ⟶ W(R, x, z))
~~~

所读回译　演算 D 可证「有 Sxz 就有 Wxz」。

R06-091　一致　从 x 到 z 的跟随 S 可以推出包含起点的系列关系 W，两个参数顺序不变。

R11-003　一致　S 与 W 的起点都是 x，终点都是 z，D 所证的方向从跟随到属于该系列。

现行回译　有 Sxz 就有 Wxz。

**[2195](notes/entries/08-Frege.md#2195)**

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D((W(R, z, y) ⟶ R(y, v) ⟶ S(R, z, v)) ⟶ W(R, z, y) ⟶ R(y, v) ⟶ W(R, z, v))
~~~

所读回译　演算 D 可证「若 Wzy、Ryv 能得 Szv，那么同样两项也可得 Wzv」。

R04-039　一致　D 中先假定两项能推出 Szv，随后在相同的 Wzy、Ryv 下，将结论换成 Wzv。

R10-078　一致　两次均以 Wzy 与 Ryv 为条件，假设中得 Szv，所要推出的改为同向的 Wzv。

现行回译　若 Wzy、Ryv 能得 Szv，那么同样两项也可得 Wzv。

**[2196](notes/entries/08-Frege.md#2196)**

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D(W(R, z, y) ⟶ R(y, v) ⟶ W(R, z, v))
~~~

所读回译　演算 D 可证「由 Wzy 和 Ryv 得 Wzv」。

R02-008　一致　两个前件在 y 处衔接，前者为 W、后者为 R，结论仍以 W 从 z 指向 v。

R09-021　一致　W 的起点始终是 z，由 y 沿 R 走向 v，D 所得正是从 z 到 v 的 W 关系。

现行回译　由 Wzy 和 Ryv 得 Wzv。

**[2197](notes/entries/08-Frege.md#2197)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(Y(R, y, W(R, x)) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

所读回译　演算 D 可证「若 y 的每个直接结果都在始于 x 的系列内，而 m 跟随 y，则 m 也在始于 x 的系列内」。

R06-100　一致　Y 量化 y 的全部直接结果，要求它们都在 x 的系列中，再凭 m 跟随 y 推出 m 也在该系列中。

R12-100　一致　前件限定 y 的所有直接结果归入 x 的系列，再由 m 跟随 y 推知该系列亦含 m。

现行回译　若 y 的每个直接结果都在始于 x 的系列内，而 m 跟随 y，则 m 也在始于 x 的系列内。

**[2198](notes/entries/08-Frege.md#2198)**

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D(W(R, z, y) ⟶ R(y, v) ⟶ ¬S(R, v, z) ⟶ W(R, z, v))
~~~

所读回译　演算 D 可证「若 Wzy、Ryv，再给非 Svz，便有 Wzv」。

R05-041　一致　由 z 到 y 的 W 接从 y 到 v 的 R，另加的是从 v 到 z 的非 S，最后所得 W 从 z 到 v。

R11-024　一致　Wzy、Ryv、非 Svz 三项的次序与方向俱合，结论保留 z 为起点而改以 v 为终点。

现行回译　若 Wzy、Ryv，再给非 Svz，便有 Wzv。

**[2199](notes/entries/08-Frege.md#2199)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(z = x ⟶ W(R, x, z))
~~~

所读回译　演算 D 可证「由 z＝x 得 Wxz」。

R06-064　一致　等式以 z 在左、x 在右，推出的是以 x 为起点、z 为终点的 W。

R10-004　一致　等式以 z 为左项、x 为右项，所得 W 的起点是 x，终点是 z，译文次序吻合。

现行回译　由 z＝x 得 Wxz。

**[2200](notes/entries/08-Frege.md#2200)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((W(R, z, x) ⟶ ¬S(R, z, x) ⟶ z = x) ⟶ W(R, z, x) ⟶ ¬S(R, z, x) ⟶ W(R, x, z))
~~~

所读回译　演算 D 可证「若从 Wzx、非 Szx 能得 z＝x，则从 Wzx、非 Szx 也能得 Wxz」。

R03-110　一致　内外两次都用 Wzx 和非 Szx，先假定它们可推出 z＝x，最后改得次序反转的 Wxz。

R08-038　一致　两次条件都是 Wzx 与非 Szx，先假设它们足以得 z＝x，再据此推出方向调换后的 Wxz。

现行回译　若从 Wzx、非 Szx 能得 z＝x，则从 Wzx、非 Szx 也能得 Wxz。

**[2201](notes/entries/08-Frege.md#2201)**

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, z, x) ⟶ C(R, x, z))
~~~

所读回译　演算 D 可证「若 Wzx，则 C(x,z)」。

R03-047　一致　从 W 的 z、x 次序转到 C 的 x、z 次序，恰与条件句的两项对应。

R07-090　一致　前件 W 的参数依次为 z、x，后件 C 的参数依次为 x、z，两处次序都吻合。

现行回译　若 x 属于始于 z 的系列，则 z 可以同 x 比较。

**[2202](notes/entries/08-Frege.md#2202)**

~~~text
∀(A : 𝒰) (R : A → A → Prop) . D((∀(e, d : A) . R(d, e) ⟶ (∀(t : A) . R(d, t) ⟶ t = e)) = U(R))
~~~

所读回译　演算 D 可证「『任取 e、d，若 Rde，则任一满足 Rdt 的 t 都同于 e』与 U(R) 内容同一」。

R06-016　一致　等号左边对任意 e、d 先给 Rde，再令每个满足 Rdt 的 t 等于 e，正是 U 的展开。

R09-082　一致　先任取 e、d，再要求 d 的所有结果 t 都等于已给结果 e。D 中所证的内容等式正以此展开 U。

现行回译　「任取 e、d，若 Rde，则任一满足 Rdt 的 t 都同于 e」与 U(R) 内容同一。

**[2203](notes/entries/08-Frege.md#2203)**

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(U(R) ⟶ (∀(d : A) . R(d, x) ⟶ (∀(t : A) . R(d, t) ⟶ t = x)))
~~~

所读回译　演算 D 可证「若 U(R)，则任意 d 只要直接通到 x，它的一切直接结果都同于 x」。

R03-081　一致　固定结果 x，再遍取能到 x 的 d，单值性保证同一 d 的任何结果 t 都等于 x。

R10-015　一致　U 表示同一输入至多有一个结果。任给 d，若 Rdx，则任一满足 Rdt 的 t 都与 x 相同。

现行回译　若 U(R)，则任意 d 只要直接通到 x，它的一切直接结果都同于 x。

**[2204](notes/entries/08-Frege.md#2204)**

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(((∀(d : A) . R(d, x) ⟶ (∀(t : A) . R(d, t) ⟶ t = x)) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x)) ⟶ U(R) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x))
~~~

所读回译　演算 D 可以证明如下条件句。固定 x，假定能由「任给 d，若 d 与 x 有关系 R，则 d 的所有 R 结果都等于 x」取得它在 y 上的实例。在这项假定下，若 R 单值且 y 与 x 有关系 R，便可断定 y 的所有 R 结果都等于 x。

R04-086　一致　首个长前提把 d 的全称断言实例化于 y，随后以单值性和 Ryx 推出 y 的任一结果都等于固定的 x。

R07-034　一致　首个条件只要求将固定 x 后的全称命题用到 y。单值性和 Ryx 给出 y 的每个结果都等于 x。

现行回译　若可从「任给 d，直接通到 x 的 d 的所有结果都等于 x」取出关于 y 的实例，那么据 U(R) 和 Ryx，便得 y 的所有结果都等于 x。

**[2205](notes/entries/08-Frege.md#2205)**

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x))
~~~

所读回译　演算 D 可证「若 U(R) 且 Ryx，则任一满足 Ryt 的 t 都等于 x」。

R06-027　一致　单值性和 Ryx 固定了 y 的结果，任取 t，若 Ryt 就须有 t 等于 x。

R12-034　一致　单值性与 Ryx 固定 y 的结果为 x，任取另一个结果 t 都须等于 x。

现行回译　若 U(R) 且 Ryx，则任一满足 Ryt 的 t 都等于 x。

**[2206](notes/entries/08-Frege.md#2206)**

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(((∀(t : A) . R(y, t) ⟶ t = x) ⟶ R(y, v) ⟶ v = x) ⟶ U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ v = x)
~~~

所读回译　演算 D 可证「若由 y 的所有结果都同于 x 能推得『Ryv 则 v＝x』，那么凭 U(R)、Ryx、Ryv 便有 v＝x」。

R03-015　一致　先假定能把关于 y 的所有结果的判断用于 v，再以单值性及 y 的两个直接结果推出 v＝x。

R12-038　一致　先假定可从关于 y 全部结果的规则推出针对 v 的条件句，后给单值性及 y 的两项结果得 v＝x。

现行回译　若由 y 的所有结果都同于 x 能推得「Ryv 则 v＝x」，那么凭 U(R)、Ryx、Ryv 便有 v＝x。

**[2207](notes/entries/08-Frege.md#2207)**

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ v = x)
~~~

所读回译　演算 D 可证「若 U(R)、Ryx、Ryv，则 v＝x」。

R04-041　一致　单值性应用于同一出发点 y 的两个结果 x、v，D 所证的等式方向正是 v 等于 x。

R11-070　一致　两条 R 边同从 y 出发，单值性使后一终点 v 等于前一终点 x，等式次序也一致。

现行回译　若 U(R)、Ryx、Ryv，则 v＝x。

**[2208](notes/entries/08-Frege.md#2208)**

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D((v = x ⟶ W(R, x, v)) ⟶ U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ W(R, x, v))
~~~

所读回译　演算 D 可证「若由 v＝x 能得 Wxv，则在 U(R)、Ryx、Ryv 下可得 Wxv」。

R05-072　一致　D 中先取由 v＝x 到 Wxv 的条件句，再在 R 单值和从 y 发出的两条 R 下推出同一 Wxv。

R07-032　一致　单值性用在共同起点 y 上，由 Ryx 与 Ryv 得 v＝x，恰合首个条件所需的等式方向。

现行回译　若由 v＝x 能得 Wxv，则在 U(R)、Ryx、Ryv 下可得 Wxv。

**[2209](notes/entries/08-Frege.md#2209)**

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ W(R, x, v))
~~~

所读回译　演算 D 可证「若 U(R)、Ryx、Ryv，则 Wxv」。

R01-030　一致　在 D 中以 U 及 y 发出的两条边为条件，最终 W 的两项依次是 x、v。

R09-107　一致　同一 y 经 R 分别到 x、v，单值性使二者相等，D 中所需结论正是以 x 为起点的 Wxv。

现行回译　若 U(R)、Ryx、Ryv，则有 Wxv。

**[2210](notes/entries/08-Frege.md#2210)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((Y(R, y, W(R, x)) ⟶ S(R, y, m) ⟶ W(R, x, m)) ⟶ U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

所读回译　演算 D 可证「若由 y 的直接结果全在始于 x 的系列中和 Sym 可得 Wxm，则由 U(R)、Ryx、Sym 可得 Wxm」。

R04-071　一致　首个前提以全部直接结果属于 x 的系列及 Sym 推出 Wxm，后半用单值性、Ryx 和 Sym 得同一结论。

R11-066　一致　内层以前述 y 的全部直接结果属于 x 系列为条件，外层以单值性和 Ryx 代入，保留 Sym 与结论 Wxm。

现行回译　若能从 y 的所有直接结果都有 Wx 和 m 跟随 y 推出 Wxm，那么由 U(R)、Ryx、Sym 即得 Wxm。

**[2211](notes/entries/08-Frege.md#2211)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((W(R, x, m) ⟶ C(R, m, x)) ⟶ U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ C(R, m, x))
~~~

所读回译　演算 D 可证「若 Wxm 足以给 C(m,x)，则在 U(R)、Ryx、Sym 下有 C(m,x)」。

R03-092　一致　Wxm 到 C(m,x) 是首项假定，余下三项分别给单值性、y 到 x 的一步和 m 跟随 y。

R09-085　一致　最先假定由 Wxm 可到 C(m,x)，再依次使用单值性、Ryx 和 Sym，D 中所得仍是 C(m,x)。

现行回译　若 Wxm 足以给 C(m,x)，则在 U(R)、Ryx、Sym 下有 C(m,x)。

**[2212](notes/entries/08-Frege.md#2212)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ C(R, m, x))
~~~

所读回译　演算 D 可证「若 U(R)、Ryx、Sym，则 C(m,x)」。

R06-094　一致　单值性之后先给 Ryx 再给 Sym，最后仍以 m 为第一参数、x 为第二参数得到 C。

R12-032　一致　先给单值性，再给从 y 到 x 的一步及 m 跟随 y，结论的参数顺序是 m、x。

现行回译　若 U(R)、Ryx、Sym，则 C(m,x)。

**[2213](notes/entries/08-Frege.md#2213)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ S(R, y, m) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

所读回译　演算 D 可证「若 U(R)、Sym、Ryx，则 C(m,x)」。

R06-067　一致　U 之后先列从 y 到 m 的 S，再列从 y 到 x 的 R，最终 C 的两个参数为 m、x。

R09-071　一致　D 所证依次使用单值性、m 跟随 y、由 y 一步到 x，结论的参数依次为 m 和 x。

现行回译　若 U(R)、Sym、Ryx，则 C(m,x)。

**[2214](notes/entries/08-Frege.md#2214)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((W(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x)) ⟶ U(R) ⟶ C(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

所读回译　演算 D 可证「若 Wmy、Ryx 足以得 C(m,x)，则由 U(R)、C(m,y)、Ryx 便可得 C(m,x)」。

R05-006　一致　第一层以 Wmy 和 Ryx 得 C(m,x)，后一层改用 U(R)、C(m,y) 和同一条 Ryx，结论不变。

R07-036　一致　原条件从 Wmy、Ryx 得 C(m,x)，新条件用单值性和 C(m,y) 配合同一 Ryx 得相同结论。

现行回译　若 Wmy、Ryx 足以得 C(m,x)，则由 U(R)、C(m,y)、Ryx 便可得 C(m,x)。

**[2215](notes/entries/08-Frege.md#2215)**

~~~text
∀(A : 𝒰) (m : A) (R : A → A → Prop) . D(((∀(y : A) . C(R, m, y) ⟶ Y(R, y, C(R, m))) ⟶ H(R, C(R, m))) ⟶ U(R) ⟶ H(R, C(R, m)))
~~~

所读回译　演算 D 可证「若从『每个 y 一有 C(m,y) 便使所有直接结果有这一性质』可收成 C(m,·) 遗传，则单值性足以得此遗传」。

R04-054　一致　先假定逐个 y 的保持条件能收成整体遗传性，再由单值性推出同一性质遗传，m 始终固定。

R09-055　一致　第一条件把“逐点传给直接结果”归为遗传性。承认这条推演后，才由单值性推出 C(m,·) 遗传。

现行回译　若从「每个 y 一有 C(m,y) 便使所有直接结果有这一性质」可收成 C(m,·) 遗传，则单值性足以得此遗传。

**[2216](notes/entries/08-Frege.md#2216)**

~~~text
∀(A : 𝒰) (m : A) (R : A → A → Prop) . D(U(R) ⟶ H(R, C(R, m)))
~~~

所读回译　演算 D 可证「若 R 单值，则固定 m 后『同 m 可比较』沿 R 遗传」。

R05-069　一致　U 表示同一起点至多有一个 R 后项，固定 m 后的 C 是可比较性，H 正表示它沿 R 遗传。

R10-092　一致　固定 m 后，C(m,t) 表示 t 与 m 可比较。H 要求这一性质由 t 传到每个 R 后项，前提是 U(R)。

现行回译　若 R 单值，则固定 m 后「同 m 可比较」沿 R 遗传。

**[2217](notes/entries/08-Frege.md#2217)**

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((H(R, C(R, m)) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y)) ⟶ U(R) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y))
~~~

所读回译　演算 D 可证「若 C(m,·) 遗传加上 Sxm、Sxy 足保 C(m,y)，则单值性加上 Sxm、Sxy 也足保 C(m,y)」。

R02-053　一致　先假设由遗传性和两个跟随关系能得 C，再以单值性替代遗传性，两个跟随关系不动。

R08-065　一致　两支均保留 Sxm、Sxy 和目标 C(m,y)，首支对 C(m,·) 的遗传要求在后一支换成 R 单值。

现行回译　若 C(m,·) 遗传加上 Sxm、Sxy 足以推出 C(m,y)，那么单值性加上 Sxm、Sxy 也足以推出 C(m,y)。

**[2905](notes/entries/10-Wittgenstein.md#2905)**

~~~text
[has : Fin(3) → Fin(3) → Prop ≔ λ(w, f : Fin(3)) . w ≠ f] (∀(w, v : Fin(3)) . ∃(f : Fin(3)) . has(w, f) ∧ has(v, f)) ∧ ¬(∃(f : Fin(3)) . ∀(w : Fin(3)) . has(w, f))
~~~

所读回译　取三个世界和三种形式。每个世界恰少一种与自己同号的形式，则每两个世界都有共同形式，却没有一种形式三处共有。

R05-082　一致　同号者恰好缺席，任取两世界才选共有形式，最后排除先选一种形式供全部世界共有。

R12-011　一致　世界与形式异号才具有该形式，故任意两世界可共用余下的号，而每种形式都缺于同号世界。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(W, O, F : 𝒰) (form : W → F → Prop) (object : W → O → Prop) (actual : W) . (∀(w : W) . ∃(f : F) . form(actual,f) ∧ form(w,f)) ⟶ (∀(w : W) (f : F) . form(w,f) ⟶ (∃(x : O) . object(w,x))) ⟶ (∀(w : W) . (∃(x : O) . object(actual,x)) ∧ (∃(x : O) . object(w,x)))
~~~

现行回译　每个设想的世界都与现实有一个共同的固定形式。若只有存在对象才能有固定形式，现实和每个设想的世界便都得有对象。

**[2930](notes/entries/10-Wittgenstein.md#2930)**

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∀(i : I) . fits(l, r, π(i))) ⟶ coherent(π, mark) ⟶ (∀(seen : O × O → Prop) . sufficient(l, r, π, mark, seen) ↔ (∀(i : I) . seen(π(i))))
~~~

所读回译　设对象可判等，每个投射到的有序对都获准，落在同一对上的标记一致。这幅图的真假由所见各对的读数决定，当且仅当投射到的每一对都可见。

R03-007　一致　同一投射的标记相合且各对获准时，所见读数能决定图的真假与覆盖所有投射对互为条件。

R07-093　一致　在投射获准且同对同标记的条件下，可见读数决定真假与所有投射对均可见互为条件。

现行回译　若图中所示的结合都可能、标记一致、对象可判等，则知道一批结合成立与否足以确定这幅图的真假，恰在这批结合包含每处所画的结合时。

**[3142](notes/entries/10-Wittgenstein.md#3142)**

~~~text
∀(n : ℕ) . [price : Option(ℕ) → ℕ ≔ λ(k : Option(ℕ)) . if k = some(n) then 0 else 1] ∀(i : Option(ℕ)) . Cheapest(price, n, sunrise(none), i) ↔ i = some(n)
~~~

所读回译　前 n 日太阳都升起。令「从第 n 日起不升」这个方案的代价为零，其余各案的代价为一。在符合这 n 日记录的方案中，前一方案是唯一代价最低的。

R02-013　一致　记录只检验 t 小于 n 的日子，恰从 n 日停升的方案才取零价，双条件表达唯一最廉。

R09-017　一致　日号从零计，前 n 个记录全为真。恰从日号 n 起不升的方案符合记录，且独享零代价。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(History, Law : 𝒰) (old, more : History → Prop) (holds : Law → History → Prop) (simpler : Law → Law → Prop) (h : Law) . Simplest(old,holds,simpler,h) ⟶ (∀(w : History) . more(w) ⟶ old(w)) ⟶ (Simplest(more,holds,simpler,h) ↔ Compatible(more,holds(h)))
~~~

现行回译　已从能和观察相合的律中采纳最简单的一条。增加观察，候选的律和简繁关系不变。它仍属最简单的相合律，恰在它仍能与观察相合时。

**[3194](notes/entries/10-Wittgenstein.md#3194)**

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) . Consequence(nor(nor(p, q), nor(p, q)) ∷ nor(p, p) ∷ [], q)
~~~

所读回译　以 N 表示或非。由 N(N(p,q),N(p,q)) 和 N(p,p) 可以推出 q。

R01-110　一致　重复或非使首式相当于 p 或 q，次式相当于非 p，两式在同一赋值下都真即有 q 真。

R09-041　一致　重复或非把非（p 或 q）还原为 p 或 q，另一前提为非 p。任一使两前提同真的赋值都使 q 为真。

现行回译　两个前提都只用联合否定来写，仍能推出 q。

**[3428](notes/entries/11-Carnap.md#3428)**

~~~text
∀(E, A, B : 𝒰) (l : E → A) (r : E → B) . ParallelComponents(l, r) ⟶ (∀(i : E) (u, v : Prop) . ∃(p : ClassOf(A)) (q : ClassOf(B)) . (∀(x, y : E) . l(x) = l(y) ⟶ (p(l(x)) ↔ p(l(y)))) ∧ (∀(x, y : E) . r(x) = r(y) ⟶ (q(r(x)) ↔ q(r(y)))) ∧ (∀(j : E) . (p(l(j)) ↔ l(j) = l(i) ∧ u) ∧ (q(r(j)) ↔ l(j) = l(i) ∧ v)))
~~~

所读回译　设两列成分双向平行。任选一次 i 和两项判断 u、v，可给左右两列各设一种用途标记，同列同值同标。在左值等于第 i 次左值的各次，两标记分别按 u、v 取真值，其余各次两标记都为假。

R01-071　一致　双向平行保证左右同值分组一致，两个标记都按是否与第 i 次左值相等分组，组内分别依 u、v，组外为假。

R07-033　一致　左右同值条件等价，故两标记均可按与第 i 次左值相同来划定范围，范围内分别取 u、v。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(E, A, B : 𝒰) (l : E → A) (r : E → B) . ParallelComponents(l, r) ⟶ (∀(i : E) . (λ(j : E) . l(j) = l(i)) = (λ(j : E) . r(j) = r(i)))
~~~

现行回译　若两列成分相随重现，则固定一次体验后，其左列成分再现的全部场合同右列成分再现的全部场合构成同一个类。

**[3613](notes/entries/12-MacFarlane.md#3613)**

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ personal(likes, early, early) ∧ assessed(likes, early, early) ∧ Required(assessed(likes), ⊤, early, late) ∧ ¬Required(personal(likes), ⊤, early, late)
~~~

所读回译　假定起初喜欢、后来不喜欢，旧断言仍有效。两种读法在原处都给真。重评时，按评估时的口味读就满足撤回条件，按发言时的口味读就不满足。

R02-012　一致　旧断言仍有效对应撤回条件中的真常项，两种读法起初均真，后来仅随评估口味的一种须撤回。

R12-029　一致　原处两读均依早期口味为真，断言仍有效时唯评估读在晚期转假，满足撤回条件。

现行回译　十岁时喜欢鱼条，二十岁时不喜欢了。当年的肯定在原处自评，按两种读法都真。若还没收回，按评估时的口味重评便须收回，按发言时的口味重评就没有触发这条规则。

**[3648](notes/entries/12-MacFarlane.md#3648)**

~~~text
∀(C : 𝒰) (L : C → Prop) (me, dog : C) . L(me) ⟶ ¬L(dog) ⟶ (∃(B : C → (C → Prop) → Prop) . B(me, personal(L, dog)) ∧ ¬B(me, assessed(L, me)))
~~~

所读回译　若琼喜欢这种食物而狗不喜欢，就能给出一种信念关系，使琼相信食物对狗可口，却不相信裸谓词「可口」所表达的内容。

R05-050　一致　personal 固定狗的喜好，assessed 随评价者而变，回译让同一个琼相信前一内容而不相信后一内容。

R10-054　一致　对狗可口固定取狗的喜好，裸谓词则随评估者取值。琼与狗好恶相反，存在同一信念关系让琼只相信前者。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A, P : 𝒰) (believes : A → P → Prop) (joan : A) (tasty, tastyForDog : P) . believes(joan, tastyForDog) ⟶ ¬believes(joan, tasty) ⟶ tastyForDog ≠ tasty ∧ ¬(∃(p : P) . (believes(joan, p) ↔ believes(joan, tastyForDog)) ∧ (believes(joan, p) ↔ believes(joan, tasty)))
~~~

现行回译　若琼相信这种狗粮对狗可口，却不相信这种狗粮可口，那么这两项内容有别。用人与内容之间的二元相信关系，若人和内容全都固定，就无法分别给这两句信念报告配上所需的真值。

**[3690](notes/entries/12-MacFarlane.md#3690)**

~~~text
∀(W : 𝒰) (p, q : W → Prop) (w : W) (r, s, t : W → Prop) . knows(p, w, ⊤, r, s) ⟶ (∀(x : W) . p(x) ⟶ q(x)) ⟶ (∃(x : W) . t(x) ∧ ¬q(x) ∧ ¬r(x)) ⟶ knows(q, w, ⊤, r, s) ∧ ¬knows(p, w, ⊤, r, t) ∧ ¬knows(q, w, ⊤, r, t)
~~~

所读回译　设两项信念都已具备。按原标准知道 p，p 逐点蕴涵 q，另一个标准收入了尚未排除的非 q 情形。则按原标准也知道 q，改用后一标准，两项都不知道。

R01-089　一致　p、q 的信念参数均取真，原标准下知识从 p 传至 q，新标准纳入未排除的非 q 情形，两项知识均不成立。

R07-063　一致　由 p 推出 q，原标准能排除非 p，故也排除了非 q。新标准有未排除的非 q 情形，它也非 p，两项知识均失效。

现行回译　若按原标准知道 p，且 p 逐点蕴涵 q，另一个标准又纳入了尚未排除的非 q 情形，那么原标准下知道 q，改用后一标准，两项都不知道。

**[3713](notes/entries/12-MacFarlane.md#3713)**

~~~text
[rain : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [dry : 𝔹 → Prop ≔ λ(b : 𝔹) . b = false] accept(indicative(fact(rain), impossibleAt(dry)), unknown) ∧ accept(possibleAt(fact(dry)), unknown) ∧ ¬allAt(unknown, λ(w : 𝔹) . ¬rain(w))
~~~

所读回译　一处无雨且街面干，一处有雨且街面不干。这个信息集接受例 20 的两项前提「若下雨，街面就不可能干」和「街面可能干」，却不接受「没有下雨」。

R04-068　一致　两处都纳入信息集，雨与干各占一处。接受两个前提后，仍有雨处使全体无雨不获接受。

R10-026　一致　信息集包含干而无雨和有雨而不干两处。限于雨处便无干的可能，原集却容许干，也未一致排除雨。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(W : 𝒰) (i, rain, dry : W → Prop) . might(i, rain) ⟶ might(i, dry) ⟶ (∀(w : W) . i(w) ⟶ rain(w) ⟶ ¬dry(w)) ⟶ accept(indicative(fact(rain), impossibleAt(dry)), i) ∧ accept(possibleAt(fact(dry)), i) ∧ might(i, λ(w : W) . ¬rain(w)) ∧ ¬allAt(i, λ(w : W) . ¬rain(w))
~~~

现行回译　雨还可能，街面干也还可能，未排除的情形中两者不同时出现。于是原信息接受「若下雨，街面就不可能干」和「街面可能干」。原信息容许没有下雨，却不接受「没有下雨」。

**[3719](notes/entries/12-MacFarlane.md#3719)**

~~~text
∀(A : 𝒰) (d : Deliberation(A)) (x, y, one : A) . topChoice(d, x) ⟶ topChoice(d, y) ⟶ ¬needs(d, x, y) ⟶ ¬needs(d, y, x) ⟶ (∀(z : A) . topChoice(d, z) ⟶ needs(d, z, one)) ⟶ duty(d, one) ∧ ¬duty(d, x) ∧ ¬duty(d, y)
~~~

所读回译　若救甲、救乙各为最优行动，彼此互不要求，且每一种最优行动都要求救人，则救人是义务，指定救甲和指定救乙这两项都不构成义务。

R01-061　一致　duty 要求所有最优行动都需要该行动，救人符合此条件，救甲与救乙各有对方作为反例。

R10-050　一致　一切最优行动都要求救人。救甲与救乙各自最优又不要求对方，分别见证另一项并非义务。

现行回译　救甲和救乙都是最优行动，救了其中一个仍可不救另一个。若每项最优行动都要求救人，就应当救人，却没有一定要救甲或一定要救乙的义务。

**[3776](notes/entries/13-Brandom.md#3776)**

~~~text
¬(∃(decode : (𝔹 → 𝔹 → Prop) → (𝔹 → Prop) → 𝔹 → 𝔹 → Prop) . ∀(input : 𝔹 → 𝔹 → Prop) (due : 𝔹 → Prop) (step : 𝔹 → 𝔹 → Prop) . (∀(a : 𝔹) . ∃(x : 𝔹) . input(x, a)) ⟶ (∀(a : 𝔹) . due(a)) ⟶ (∀(a, b : 𝔹) . step(a, b) ⟶ a ≠ b) ⟶ (∃(a, b : 𝔹) . step(a, b)) ⟶ (∀(a, b : 𝔹) . decode(input, due, a, b) ↔ step(a, b)))
~~~

所读回译　两个词各有应用入口，也都可以追问。即使限定推论关系至少有一步且没有从一个词回到自身的单步，仍不存在一种办法能只凭入口和追问资料还原每一种这样的推论关系。

R02-004　一致　否定的是对一切合格关系通用的解码法，入口全有、均可追问、非空和无自环都保留了。

R12-059　一致　两个词都有入口且都可追问，推论非空且无自环，所排除的是只读前两类资料就能统一还原推论的办法。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(O, C : 𝒰) (applies : C → O → Prop) (follows : C → C → Prop) (description : C → Prop) (p : C) (x : O) . description(p) ⟶ applies(p,x) ⟶ (∀(c : C) . description(c) ⟶ (∃(d : C) . d ≠ c ∧ description(d) ∧ follows(c,d))) ⟶ (∀(c, d : C) . follows(c,d) ⟶ applies(c,x) ⟶ applies(d,x)) ⟶ (∃(q : C) . q ≠ p ∧ description(q) ∧ follows(p,q) ∧ applies(q,x))
~~~

现行回译　设用某个概念描述眼前的对象是合宜的。若描述总有通向别的描述的推论后果，这一次又能实行那步推论，就有另一个描述也合于这同一对象。

**[3802](notes/entries/13-Brandom.md#3802)**

~~~text
∀(O, K, M, S : 𝒰) (ordinary : M → O) (science : S → O) (feature : K → O → Prop) (m : M) . (∀(s : S) . ∃(k : K) . feature(k, ordinary(m)) ∧ ¬feature(k, science(s))) ⟶ ¬imageCoverage(ordinary, science)
~~~

所读回译　给定一个日常词。若对每个科学候选词，都有一项性质为这个日常词的所指具有、其候选词的所指不具有，就无法给所有日常词配出同指的科学词。

R03-023　一致　对每个科学候选词可另找区分性质，固定的日常词便无同指项，足以否定全面覆盖。

R12-041　一致　日常词 m 固定，各个科学候选词可分别由不同性质排除同指，由此否定对全部日常词的覆盖。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(M, S, O, C : 𝒰) (manifest : M → O → Prop) (science : S → O → Prop) (remains : O → C → Prop) (violin : M) (v : O) . manifest(violin,v) ⟶ (∀(s : S) (x : O) . science(s,x) ⟶ ¬(∀(c : C) . remains(x,c) ↔ remains(v,c))) ⟶ (∀(s : S) (x : O) . science(s,x) ⟶ x ≠ v) ∧ ¬(∀(x : O) . (∃(m : M) . manifest(m,x)) ⟶ (∃(s : S) . science(s,x)))
~~~

现行回译　若用科学词项能指明的候选者没有一个与这把小提琴的持存条件全都相合，每个候选者便都同琴有别。既然日常的「这把琴」确有所指，科学图景就未能包括日常用语的全部所指。

**[3826](notes/entries/13-Brandom.md#3826)**

~~~text
∀(W, C : 𝒰) (answer : W → C → Prop) (withhold : W → Prop) . (∀(w : W) (c : C) . answer(w, c) ⟶ (∃(v : W) . answer(v, c) ∧ ¬withhold(v))) ⟶ (∃(c : C) . shopMoves(answer, withhold, seems(c))) ⟶ (∃(c : C) . shopMoves(answer, withhold, seems(c)) ∧ shopMoves(answer, withhold, actual(c))) ∧ ¬(∀(m : Idiom(C)) . shopMoves(answer, withhold, m) ⟶ (∃(c : C) . m = seems(c)))
~~~

所读回译　若每次应答都有一次同内容且未暂缓判断的应答，又有一次「看似如此」的用法，就有同一内容既能说「看似如此」，又能直陈「确是如此」。可作出的言语动作不会全属前一种。

R06-075　一致　同一内容可分别有暂缓与未暂缓的应答，因而两种说法均可用，且可用说法不全是“看似如此”。

R11-107　一致　暂缓判断和未暂缓的应答可发生在不同场合，但内容相同，故有同一内容的两种用法，且排除所有动作都属看似。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A : 𝒰) (discriminates, reasonsWithGreen, observesGreen : A → Prop) (parrot, colorBlind : A) . (∀(a : A) . observesGreen(a) ⟶ discriminates(a) ∧ reasonsWithGreen(a)) ⟶ discriminates(parrot) ⟶ ¬reasonsWithGreen(parrot) ⟶ reasonsWithGreen(colorBlind) ⟶ ¬discriminates(colorBlind) ⟶ ¬observesGreen(parrot) ∧ ¬observesGreen(colorBlind) ∧ ¬(∀(a : A) . discriminates(a) ⟶ observesGreen(a)) ∧ ¬(∀(a : A) . reasonsWithGreen(a) ⟶ observesGreen(a))
~~~

现行回译　若观察报告绿色要求既能看出绿又会用这个词推论，能辨绿却不会推论的鹦鹉和会作推论却不能这样辨绿的色盲说话者，都还不能作这种观察报告。两项本领各自都不足以成事。

**[3833](notes/entries/13-Brandom.md#3833)**

~~~text
¬(∃(read : List(Option(𝔹)) → Prop) . ∀(j : Option(𝔹) → Option(𝔹)) . distinguishes(j) ⟶ (read(map(j, some(true) ∷ some(false) ∷ [])) ↔ j(none) = some(true)))
~~~

所读回译　在对三项的回答中至少有一项肯定、一项否定，允许有空白。不存在一种读法，总能只凭指定的前两项回答判定第三项是否获肯定。

R06-001　一致　三答中须有肯定和否定，前两答相同而第三答可以不同，故不存在能统一判别第三答是否肯定的读法。

R12-033　一致　肯定和否定须至少各出现一次，空白仍可用。被否定的是仅凭头两项就能对所有回答判准第三项肯定与否的读法。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(A, C, I, H : 𝒰) (grasps : A → C → Prop) (uses : I → C → Prop) (takesAsGood : A → I → Prop) (retains, retracts : A → I → H → Prop) . (∀(a : A) (c : C) . grasps(a,c) ⟶ (∃(i : I) . uses(i,c) ∧ takesAsGood(a,i))) ⟶ (∀(a : A) (i : I) . takesAsGood(a,i) ⟶ (∃(h : H) . retains(a,i,h) ∨ retracts(a,i,h))) ⟶ (∀(a : A) (c : C) . (∀(i : I) (h : H) . uses(i,c) ⟶ ¬retains(a,i,h) ∧ ¬retracts(a,i,h)) ⟶ ¬grasps(a,c))
~~~

现行回译　若掌握描述概念就要认可某项用到它的推论，而认可推论本来就包括能就某些附加前提判断该保留还是撤回推论，那么连一次这种判断也不会作，就谈不上掌握这个概念。

**[3900](notes/entries/13-Brandom.md#3900)**

~~~text
∀(X, C, D, M, S, O : 𝒰) (ordinary : M → X) (science : S → X) (ref : X → O) (o : C → X → Prop) (s : D → X → Prop) . (∀(a, b : X) . ref(a) = ref(b) ⟶ agrees(o, a, b)) ⟶ (∀(d : D) (x : X) . s(d, x) ⟶ (∃(c : C) . o(c, x) ∧ (∀(y : X) . o(c, y) ⟶ s(d, y)))) ⟶ (∀(m : M) . (∀(t : S) . ∃(d : D) . s(d, ordinary(m)) ∧ ¬s(d, science(t))) ⟶ ¬imageCoverage(λ(u : M) . ref(ordinary(u)), λ(t : S) . ref(science(t))))
~~~

所读回译　设同指保证普通描述一致，且每次倾向适用都有足以保证该倾向的普通描述。给定一个日常词，若对每个科学候选词，都有一项倾向适用于这个日常词却不适用于该候选词，就不存在覆盖所有日常词的同指对应。

R02-067　一致　针对每个科学候选可分别取一项区分倾向，配合同指及描述条件，结论否定覆盖全部日常词。

R11-102　一致　同指保证普通描述一致，每项已适用的倾向又有足以推出它的描述。固定日常词后，各科学候选可有各自的区别倾向。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(N, O, H : 𝒰) (manifest, scientific : N → Prop) (ref : N → O) (remains : N → H → Prop) (admitted : H → Prop) (m : N) . manifest(m) ⟶ (∀(h : H) (u, v : N) . admitted(h) ⟶ ref(u) = ref(v) ⟶ remains(u,h) ⟶ remains(v,h)) ⟶ (∀(s : N) . scientific(s) ⟶ (∃(h : H) . dividesOnSurvival(remains,m,s,h))) ⟶ ((∀(v : N) . manifest(v) ⟶ (∃(s : N) . scientific(s) ∧ ref(v) = ref(s))) ⟶ (∃(s : N) . scientific(s) ∧ ref(m) = ref(s) ∧ (∃(h : H) . dividesOnSurvival(remains,m,s,h) ∧ ¬admitted(h)) ∧ (∀(h : H) . dividesOnSurvival(remains,m,s,h) ⟶ ¬admitted(h)))) ∧ ((∀(s : N) . scientific(s) ⟶ (∃(h : H) . dividesOnSurvival(remains,m,s,h) ∧ admitted(h))) ⟶ ¬(∀(v : N) . manifest(v) ⟶ (∃(s : N) . scientific(s) ∧ ref(v) = ref(s))))
~~~

现行回译　取一个日常词项，假定它和每一个科学词项在持存条件上都有差别。在准许同指替换的情形中，同指项所说的东西必须同存同亡。要保住同指要求，就得为这个日常词找到一个同指的科学词，二者的每一项持存差异都在准许替换的范围之外。若每个科学词和这个日常词之间都还有一项持存差异落在准许替换的范围内，同指要求就不能成立。

**[3908](notes/entries/13-Brandom.md#3908)**

~~~text
∀(T, R, I, W : 𝒰) (users : W → I → Prop) (actual : W → T → Prop) . (∀(w : W) (t : T) . actual(w, t) ⟶ (∃(i : I) . users(w, i))) ⟶ (∀(access : W → W → Prop) (role : T → R) (s : T) (category : T → Prop) . category(s) ⟶ respects(role, category) ⟶ (∀(w : W) . neverUsers(users, w) ⟶ ¬distributed(actual(w), role, s, category)) ∧ ((∀(w : W) . neverUsers(users, w) ⟶ distributed(virtualAt(access, actual, w), role, s, category)) ↔ (∀(w : W) . neverUsers(users, w) ⟶ (∃(v : W) . access(w, v) ∧ (∃(i : I) . users(v, i)) ∧ (∃(t : T) . actual(v, t) ∧ role(t) = role(s))))))
~~~

所读回译　假定有项在某段历史中实际使用，该历史就有使用者。设样本 s 属于所论类别，同职项的归类一致。在每段从无使用者的历史中，实际域上的分配判断都失败。虚拟域上的判断在所有这类历史中都成立，当且仅当从每段这样的历史都能到达一段有使用者且实际用到与 s 同职的表达式的历史。

R06-056　一致　实际分配需有同职实例，故无使用者时失败。虚拟分配对每段此类历史各要求可达一段既有人又有同职实例的历史。

R11-078　一致　无使用者使实际域缺见证。虚拟域判断在所有这类历史中成立，恰需每段各能到达有使用者及同职实用项的历史。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(L, E : 𝒰) (possible, actual, hasUsers : L → Prop) (belongs : E → L → Prop) (asTriangular, adjective : E → Prop) . (∀(l : L) . actual(l) ⟶ hasUsers(l)) ⟶ (∀(l : L) . ¬hasUsers(l)) ⟶ (∃(l : L) (e : E) . possible(l) ∧ belongs(e,l) ∧ asTriangular(e)) ⟶ (∀(l : L) (e : E) . possible(l) ⟶ belongs(e,l) ⟶ asTriangular(e) ⟶ adjective(e)) ⟶ (∃(e : E) . asTriangular(e) ∧ adjective(e) ∧ (∃(l : L) . possible(l) ∧ belongs(e,l)) ∧ ¬(∃(l : L) . actual(l) ∧ belongs(e,l)))
~~~

现行回译　设从来没有说话者，而现实语言总得有人使用。若有一种可能的语言含有与 triangular 同职的表达式，这些同职项又都算形容词，就能指出这样一个形容词的型，虽属某种可能语言，却不属于那一世界的任何现实语言。

**[3913](notes/entries/13-Brandom.md#3913)**

~~~text
∀(T, R : 𝒰) (role : T → R) (c : T → Category) . (∀(t, u : T) . role(t) = role(u) ⟶ c(t) = c(u)) ⟶ (∀(s : T) . c(s) = adjective ⟶ asCategory(role, c, inl(s), adjective) ∧ ¬asCategory(role, c, inl(s), dst) ∧ asCategory(role, c, inr(s), dst) ∧ ¬asCategory(role, c, inr(s), adjective))
~~~

所读回译　设同职项的文法类别相同，原样本为形容词。第一层是形容词而非分配式单称词，第二层是分配式单称词而非形容词。

R05-075　一致　同职者同类别保证第一层随样本为形容词，第二层的文法固定为分配式单称词，两层互斥的否定项也齐全。

R08-032　一致　同职保持类别时，左注入沿用样本形容词类别，右注入取分配式单称词，两个反向分类都被排除。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(E : 𝒰) (predicative, dst : E → Prop) (dot, formThe : E → E) (role : E → E → Prop) (triangular : E) . predicative(triangular) ⟶ (∀(x : E) . dst(formThe(dot(x)))) ⟶ (∀(x : E) . predicative(x) ⟶ ¬dst(x)) ⟶ (∀(x, y : E) . role(x,y) ⟶ ((predicative(x) ↔ predicative(y)) ∧ (dst(x) ↔ dst(y)))) ⟶ (∀(x : E) . role(x,triangular) ⟶ predicative(x) ∧ ¬dst(x)) ∧ (∀(x : E) . role(x,formThe(dot(triangular))) ⟶ dst(x) ∧ ¬predicative(x)) ∧ ¬role(triangular,formThe(dot(triangular)))
~~~

现行回译　拿 triangular 来举例，同职项都是谓词，不是分配式单称词。先加点引号再冠以 the，用所得表达来举例，同职项都是分配式单称词，不是谓词。依这两类语法作用互斥的条件，两种样本就不能同职。

**[4012](notes/entries/14-Velleman.md#4012)**

~~~text
∀(live : Scene → Prop) . live(street) ⟶ (∀(identifies : Scene → 𝔹 → Prop) . (∀(x : Scene) (i : 𝔹) . intends(x, i) ⟶ intends(x, notᵦ(i)) ⟶ identifies(x, i)) ⟶ (common(afterNews(live), street, λ(x : Scene) . ∀(i : 𝔹) . intends(x, i)) ∧ common(afterNews(live), street, λ(x : Scene) . ∀(i : 𝔹) . identifies(x, i)) ↔ ¬(live(doorway) ∧ live(gathering))))
~~~

所读回译　设公开修正保留了街上这一场景。在三个场景中，双方若都有意向，便都能识别该行动。修正后从街上看，「双方都有意向」与「双方都能识别」同时成为共同知识，当且仅当门口与聚会没有同时保留。

R04-048　一致　共同知识的两项都从街上按修正后的关系求得，右边只排除门口与聚会同时保留。

R08-019　一致　保留街景并给定双方意向足以识别的条件后，两项共同知识的合取等价于门口、聚会不全保留。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(P O : 𝒰) (gives takes : P → O → Prop) (handoff : P → P → O → Prop) (wallet : O) (victim robber : P) . victim ≠ robber ⟶ gives(victim,wallet) ⟶ takes(robber,wallet) ⟶ (∀(p q : P) . gives(p,wallet) ⟶ takes(q,wallet) ⟶ handoff(p,q,wallet)) ⟶ ∃(p q : P) . p ≠ q ∧ gives(p,wallet) ∧ takes(q,wallet) ∧ handoff(p,q,wallet)
~~~

现行回译　在这次劫财的遭遇中，受害者交出钱包，劫匪接过它。若这两项举动合在一起构成该次交接，就有两名有别的参与者，交出和接过的是同一只钱包，共同完成的是这次交接。

**[4071](notes/entries/14-Velleman.md#4071)**

~~~text
∃(p, first, later : ℕ → Prop) . (∃(t : ℕ) . p(t)) ∧ (∃(t : ℕ) . later(t)) ∧ ¬collision(p, later) ∧ collision(p, first)
~~~

所读回译　存在一段有过认真投入的历程，以及两种记录认出问题的方式。一种记录至少有一次认出，却从不与投入同时发生。另一种记录至少有一次认出与投入同时发生。

R04-019　一致　投入和 later 各有实例却没有同刻实例，first 则与投入共享至少一个时刻，正合两种记录。

R07-070　一致　两种记录共用同一投入历程，一种曾认出但从未与投入同刻，另一种至少有一刻两者并存。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(speaking aware : ℕ → Prop) (learn : ℕ) . aware(learn) ⟶ (∀(u v : ℕ) . u < v ⟶ aware(u) ⟶ aware(v)) ⟶ (∃(t : ℕ) . learn < t ∧ speaking(t)) ⟶ ∃(t : ℕ) . learn < t ∧ speaking(t) ∧ aware(t)
~~~

现行回译　发言者得知议案已经通过，在这段发言里始终记着所知的结果，得知以后还有支持这项议案的话说出口。那么有一个晚于得知的时刻，他既在发言，也知道议案已经通过。

**[4125](notes/entries/15-Weatherson.md#4125)**

~~~text
∃(k : (Pair → Prop) → Prop) (basic : 𝔹 → (Pair → Prop) → Prop) (allowed : (Pair → Prop) → Prop) (rat : Pair → Prop) . (∀(p : Pair → Prop) . k(p) ⟶ p(⟨true, true⟩)) ∧ k(blueFixed) ∧ basic(false, blueFixed) ∧ ¬basic(true, blueFixed) ∧ (∀(p : Pair → Prop) . k(p) ∧ basic(true, p) ↔ permitsExclusion(allowed, p)) ∧ (∀(d : Pair → Prop) (a : Pair) . allowed(d) ⟶ Best(prize, d, a) ⟶ rat(a)) ∧ rat(redTrue) ∧ ¬rat(blueTrue)
~~~

所读回译　可使知识在红蓝均真的实际情形全为真，蓝句一直为已知，起初基本，入局后不再基本。局内一项命题已知且基本，当且仅当有一张非空许可表只留它为真的列。每张许可表上逐列最优的选项都合理。在这组安排中，选红真合理，选蓝真不合理。

R05-016　一致　蓝句保持已知而失去基本性，非空许可表刻画局内已知且基本，逐列最优推出合理，红蓝选择的判断俱全。

R08-090　一致　蓝句保持已知而基本性改变，非空许可表刻画局内已知且基本，逐列最优足保合理，红真与蓝真的评价相反。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(Q, P : 𝒰) (known, basic, evidence : Q → P → Prop) (history, reliability : Q) (report : P) . (∀(q : Q) (p : P) . evidence(q, p) ↔ known(q, p) ∧ basic(q, p)) ⟶ evidence(history, report) ⟶ ¬evidence(reliability, report) ⟶ known(history, report) ∧ basic(history, report) ∧ (known(reliability, report) ⟶ ¬basic(reliability, report))
~~~

现行回译　若证据恰是可作基本理由的知识，且史书所载的一件事在研究历史时算证据、考察这本书的可靠性时不算，前一项考察中就知道它且可直接以它为理由。后一项考察中，若还知道它，它便不再是基本理由。

**[4188](notes/entries/15-Weatherson.md#4188)**

~~~text
∀(base : Prop) (v, h : ℕ) . base ⟶ v < h ⟶ verdict(base, v, h, h) ∧ ¬verdict(base, v, h, v) ∧ ¬sameRoute(base, v, h, h)
~~~

所读回译　设两张钞票原先同值 v，通常条件已满足，预取一张真会使该张估值升到 h＞v。只查是否仍同分，预取两张都真能过关，只预取第一张真便过不了关。对合取再查答复途径，也过不了关。

R04-073　一致　两估值同时升高仍同分，单升第一张则不同分。再比答复所经途径时，即使同分也不相同。

R07-050　一致　两张同升至 h 保持同分，只有第一张升高便失去同分。即便同分，预取和比较风险的答复途径仍异。

现行回译　取两张钞票，原先同得 v，给定真钞时相应一张得 h，且 v 小于 h。若一般条件满足，只看是否同分，给定全真能过关，只给定第一张真就过不了关。对全真再核对得出平局的方法，也过不了关。

**[4245](notes/entries/15-Weatherson.md#4245)**

~~~text
∀(b, mistake, might : Prop) (threshold : ℕ) . threshold ≤ 999 ⟶ (b ⟶ mistake) ⟶ ¬mistake ⟶ might ⟶ ¬(threshold ≤ 999 ⟶ b) ∧ ((threshold ≤ 999 ⟶ b) ⟶ b ∧ might)
~~~

所读回译　设门槛不超过 999，相信这项落空的预报就会犯错，玛丽没有犯错，且已承认预报可能落空。则达到门槛不能保证她相信预报。若仍假定达到门槛即相信，就会把相信预报和承认它可能落空一起归给她。

R03-045　一致　相信会犯错，未犯错即未信，故达标不足以保证相信。另假定达标就信，才会同时归给她两项态度。

R11-015　一致　门槛已达，信则错而未错，故可否定达标即信的规则。再假设该规则便同时得到相信和承认可能落空。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀(believesEvent, saysMightFail, believesMightFail : Prop) (threshold : ℕ) . threshold ≤ 999 ⟶ (threshold ≤ 999 ⟶ believesEvent) ⟶ saysMightFail ⟶ (saysMightFail ⟶ believesMightFail) ⟶ believesEvent ∧ believesMightFail
~~~

现行回译　假定门槛至多为千分之九百九十九，达到它就算相信事情会发生。若玛丽真诚地说事情可能不发生，且凭这句答复能归给她对这种可能的信念，就会把事情会发生和事情可能不发生两项信念一同归给她。

**[4309](notes/entries/15-Weatherson.md#4309)**

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] (∀(a, e : 𝔹) . rationalizes(k, x, a, e) = interpreter(a, e)) ∧ (∀(a, e : 𝔹) . take(k, x, a, e) = 16 · betReturn(loss, a, e)) ∧ mutualReplies(k, 16 · k, true) ∧ mutualReplies(k, 0, false))
~~~

所读回译　任给整数 L＞9，取 k＝L＋1、x＝16(L−9)。在这个 x 上，解释者逐格得分等于原表，人方逐格收益为下注表的十六倍。人的切换点 16k 与恒纳入、切换点 0 与恒排除，这两组在容许的信号和状态范围内都互为最佳回应。

R02-003　一致　两项逐格等式共用同一 k 和 x，两组切换点与恒定回应的配对及容许范围也相符。

R12-048　一致　两表的逐格等式都在 x＝16(L−9) 处成立，另两组最佳回应分别取 16k 配纳入、零配排除。

现行回译　取整数 L＞9，令 k＝L＋1，x＝16(L−9)。在这个 x 上解释者四格的得分与配合表相同，人的收益逐格等于赌注收益的十六倍。恒计入 p 配以人的切换点 16k、恒排除 p 配以切换点零，在指定的信号和状态范围内都相互构成最佳回应。

### 《老子》《论语》与宋明三章

列出 132 项。在本组全部题目中，回译有 132 项调整，符号释义有 120 项调整。

**[DDJ-004](../catalog/texts/Daodejing.md#ddj-004)**

~~~text
∃ K : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ w, ∃ p, K(w,p) ∧ ∀ q, K(w,q) ⟶ q = p) ∧ ¬ (∃ p, ∀ w, K(w,p))
~~~

所读回译　存在一种安排，每个可能情形中各有唯一来源，却没有一个候选者在所有可能情形中都是来源。

题面符号　w 从 𝔹 中取的两种容许情形 · p、q 两个候选来源 · K(w,p) 此情形中道由 p 所出

R05-039　一致　唯一性逐个情形成立，末项单独否定存在一个贯穿所有情形的来源，两个量词层次清楚。

R12-015　一致　唯一性限定在各自情形内，末项另排除同一来源通行于全部情形，量词分合准确。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (G H D : X ⟶ Prop) (P K : Prop), (∃ x, D(x) ∧ ¬ G(x)) ⟶ (∃ x, D(x) ∧ ¬ H(x)) ⟶ (¬ (∀ x, D(x) ⟶ G(x)) ⟶ ¬ (∀ x, D(x) ⟶ H(x)) ⟶ P) ⟶ (¬ K) ⟶ P ∧ ¬ K
~~~

现行回译　若道之用各有地所不能载、天所不能覆之处，并依注文从天地所不能尽及说它似在天帝之先，就可在未能指明它由谁而出的同时，作此比拟。

现行符号　X 作用所及的范围 · G 地载所及 · H 天覆所及 · D 道之用所及 · P 道似在天帝之先 · K 已知其所出

**[DDJ-005](../catalog/texts/Daodejing.md#ddj-005)**

~~~text
∀ (F : ℕ ⟶ ℕ), (∀ n, F(n) < F(n + 1)) ⟶ (∀ n, ∃ m, n < m ∧ F(n) < F(m)) ∧ ¬ ∃ n, ∀ m, F(m) ≤ F(n)
~~~

所读回译　若每多鼓动一次，累计出气量就增加，则任给一个次数，都有更晚的次数使累计量更大，故无一次达到全程最大值。

题面符号　n 鼓动次数 · F(n) 累计出气量的计数 · \< 严格增加

R05-056　一致　累计量逐次严格增加，回译既给出每个次数之后累计量更高的见证，也排除了达到全程最大值的次数。

R08-105　一致　相邻两次的累计量严格增加，故任给一次都有以后的次数使累计量更大，也没有一次达到全程最大值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (T S : 𝒰) (W G : T ⟶ S ⟶ Prop) (I : Prop), (I ⟶ ∃ t s, W(t,s) ∧ ¬ G(t,s)) ⟶ (∀ t s, W(t,s) ⟶ G(t,s)) ⟶ ¬ I
~~~

现行回译　若籥自己有意要作某种声音，便至少有一次不能供应吹者所求，因而能在各次场合都应所求的籥，须无这种先定之意。

现行符号　T 吹奏的各次场合 · S 所求之声 · W(t,s) 这次要发此声 · G(t,s) 籥可供此声 · I 籥自有意于为声

**[DDJ-009](../catalog/texts/Daodejing.md#ddj-009)**

~~~text
∀ (P W : 𝒰) (K : P ⟶ W ⟶ Prop), (∀ p, ¬ ∃ w, K(p,w)) ↔ ¬ (∃ w p, K(p,w))
~~~

所读回译　没有谁能在某种允许的情形中长保这些金玉，当且仅当不存在一种允许的情形让其中某人长保这些金玉。

题面符号　P 可能的守护者 · W 本例允许的情形 · K(p,w) 此人在该情形中长保这些金玉

R06-055　一致　左边逐人排除可长保金玉的情形，右边交换检索顺序，排除任何情形与守护者这样的组合。

R10-043　一致　左边逐人排除可长保金玉的情形，右边排除情形与人的任何合适配对，中文给出了双向等价。

现行回译　没有谁能在所论情形中长保这些金玉，等价于找不到一个情形和一位能在其中长保这些金玉的人。

现行符号　P 可能的守护者 · W 这里所及的情形 · K 某人能在该情形长保这些金玉

**[DDJ-010](../catalog/texts/Daodejing.md#ddj-010)**

~~~text
∀ (X : 𝒰) (B O A R N M : X ⟶ Prop), (∃ x, (B(x) ∧ ¬ O(x)) ∧ (A(x) ∧ ¬ R(x)) ∧ (N(x) ∧ ¬ M(x))) ⟶ ¬ (∀ x, B(x) ⟶ O(x)) ∧ ¬ (∀ x, N(x) ⟶ M(x))
~~~

所读回译　若至少有一物被生养而不被据有，施为者不恃功，也不主宰所养之物，则「凡有所生必据有」与「凡有所养必主宰」分别被反驳。

题面符号　X 所育之物 · B 生 · O 据有 · A 为 · R 恃功 · N 长养 · M 主宰，六谓词的行动者固定

R03-100　一致　同一所育之物见证生而不有、为而不恃、养而不主，恰能分别反驳据有和主宰两条通则。

R10-077　一致　同一物上有生而不占、为而不恃、养而不宰，结论分别否定生必占与养必宰两条通则。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (O F B J G P R M : X ⟶ Prop), (∀ x, O(x) ⟶ B(x)) ⟶ (∀ x, F(x) ⟶ J(x)) ⟶ (∀ x, B(x) ⟶ ¬ P(x)) ⟶ (∀ x, J(x) ⟶ ¬ R(x)) ⟶ (∀ x, G(x) ⟶ ¬ M(x)) ⟶ ∀ x, O(x) ∧ F(x) ∧ G(x) ⟶ (B(x) ∧ ¬ P(x)) ∧ (J(x) ∧ ¬ R(x)) ∧ (G(x) ∧ ¬ M(x))
~~~

现行回译　依注文，若养者不塞其原、不禁其性，物又自长足，则物自生而生者不据有，自济而为者不恃功，自长足而养者不主宰其成。

现行符号　X 所育之物 · O 不塞其原 · F 不禁其性 · B 物自生 · J 物自济 · G 物自长足 · P 生者据有 · R 为者恃功 · M 长者主宰

**[DDJ-011](../catalog/texts/Daodejing.md#ddj-011)**

~~~text
∀ (X : 𝒰) (M E U : X ⟶ Prop), (∀ x, U(x) ⟶ E(x)) ⟶ (∃ x, M(x) ∧ ¬ E(x)) ⟶ (∃ x, M(x) ∧ ¬ U(x)) ∧ ¬ (∀ x, M(x) ⟶ U(x))
~~~

所读回译　如果能盛物须有空处，且有陶壁仍在而空处已失的状态，就存在有壁而不能盛物的状态，故陶壁本身不足以保证可盛物。

题面符号　X 器物所处状态 · M 陶壁仍在 · E 有可容物的空处 · U 可用以盛物

R03-051　一致　原有的陶壁尚在而无空处的状态就不能盛物，它也见证了有壁未必可用。

R09-051　一致　可盛物要求有空处，失去空处而壁仍在的状态就见证有壁却不能盛物，同时否定有壁一概可盛物。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (C U V L : X ⟶ Prop), (∀ x, C(x) ⟶ L(x) ⟶ U(x)) ⟶ (∀ x, U(x) ⟶ V(x)) ⟶ ∀ x, C(x) ⟶ L(x) ⟶ U(x) ∧ V(x)
~~~

现行回译　若陶器所给的便利有赖于能受物，能受物又有赖于器中空处，那么陶土成器而有这一便利时，既能受物，也有容物的空处。

现行符号　X 器物 · C 埏埴成器 · U 用以受物 · V 有容物的空处 · L 所成之器有利

**[DDJ-013](../catalog/texts/Daodejing.md#ddj-013)**

~~~text
∀ (E : 𝒰) (G L S : E ⟶ Prop), (∀ e, G(e) ⟶ S(e)) ⟶ (∀ e, L(e) ⟶ S(e)) ⟶ (∃ e, L(e) ∧ ¬ G(e)) ⟶ (∀ e, G(e) ∨ L(e) ⟶ S(e)) ∧ ¬ (∀ e, S(e) ⟶ G(e))
~~~

所读回译　若得宠、失宠都使人若惊，且有一次失而未得，那么两类变动都能带来若惊，而若惊并不足以断定当时得宠。

题面符号　E 宠遇变动的时刻 · G 得宠 · L 失宠 · S 若惊

R02-105　一致　失而未得的时刻兼有若惊，故足以否定若惊必得宠，两类变动各自足以若惊也保留了。

R11-075　一致　得与失分别足以致惊，失而未得的那一次又是若惊却未得的反例，故逆向判断不成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (E : 𝒰) (G L S : E ⟶ Prop), (∀ e, G(e) ⟶ S(e)) ⟶ (∀ e, L(e) ⟶ S(e)) ⟶ ∀ e, G(e) ∨ L(e) ⟶ S(e)
~~~

现行回译　若得宠时若惊，失宠时亦若惊，则凡所说的得宠、失宠之际都有若惊之状。

现行符号　E 宠遇变动的场合 · G 得宠 · L 失宠 · S 若惊

**[DDJ-015](../catalog/texts/Daodejing.md#ddj-015)**

~~~text
∀ (k : ℕ), (0 < k) ⟶ ∃ C : ℕ ⟶ Prop, (∀ n, n < k ⟶ ¬ C(n)) ∧ (∀ n, k ≤ n ⟶ C(n)) ∧ ¬ C(0) ∧ ∃ n, C(n)
~~~

所读回译　任给正时刻 k，都可安排一个过程，在 k 之前均未清，从 k 起一直清，且有后来已清而初时未清的情形。

题面符号　n 静置后的时刻 · C(n) 此时已清 · k 拟议的清澈时刻，初时记作 0

R04-021　一致　过程可随正数 k 而定，k 本身已清，零时未清，故清澈的见证确在初时之后。

R10-022　一致　对每个正 k 分别选清澈过程，k 前全不清，含 k 在内往后全清，初时未清和后来有清也都给出。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (T A Q M C L B : X ⟶ Prop), (∀ x, T(x) ⟶ C(x) ⟶ Q(x) ⟶ L(x)) ⟶ (∀ x, A(x) ⟶ C(x) ⟶ M(x) ⟶ B(x)) ⟶ ∀ x, C(x) ⟶ (T(x) ⟶ Q(x)) ⟶ (A(x) ⟶ M(x)) ⟶ (T(x) ⟶ L(x)) ∧ (A(x) ⟶ B(x))
~~~

现行回译　若对浊者详慎地静之可得清，对安者详慎地久动之可得生，则能详慎而遇浊施静、遇安久动，便各得其相应的结果。

现行符号　X 所治之物及其当时情形 · T 浊 · A 安 · Q 静之 · M 久动之 · C 详慎 · L 清 · B 生

**[DDJ-017](../catalog/texts/Daodejing.md#ddj-017)**

~~~text
∃ (S K : 𝔹 ⟶ Prop) (A : Prop), (∀ p, K(p) ∧ S(p)) ∧ A ∧ ¬ ((∀ p, S(p)) ⟶ ¬ A)
~~~

所读回译　可以有两位都知道在上者存在并都说事情自然而成的百姓，同时在上者确曾助成。所以在这个模型中，从全体如此报告推到全无助成的条件式为假。

题面符号　𝔹 两名百姓 · S(p) 此人自述事情自然而成 · K(p) 此人知道在上者存在 · A 在上者曾有所助

R04-072　一致　两位百姓各兼知情与自述，助成也为真，因而“全体如此报告便无助成”整个条件式为假。

R07-019　一致　两人都知情且都报告自然完成，助成又确实存在，故从全体报告到无助成的条件式为假。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (B F : Prop) (K S R : P ⟶ Prop), (B ⟶ ∀ p, K(p)) ⟶ (B ⟶ F ⟶ ∀ p, S(p)) ⟶ (B ⟶ F ⟶ ∀ p, ¬ R(p)) ⟶ B ⟶ F ⟶ ∀ p, K(p) ∧ S(p) ∧ ¬ R(p)
~~~

现行回译　把开头与末段连读，太上在位而功成事遂时，百姓各自知道有这位居上者，说自己如此，却不知事情何以如此做成。

现行符号　P 百姓 · B 在上者为太上 · F 功成事遂 · K 知有居上者 · S 自言我自然 · R 知事成之所由

**[DDJ-018](../catalog/texts/Daodejing.md#ddj-018)**

~~~text
∃ D C M : 𝔹 ⟶ Prop, (∀ i, C(i)) ∧ (∀ i, M(i) ↔ D(i)) ∧ (∃ i, D(i) ∧ M(i)) ∧ ∃ j, ¬ D(j) ∧ C(j) ∧ ¬ M(j)
~~~

所读回译　可使孝慈之行在两种情形下都存在，其名显出恰与失和相应，且确有失和而显名、和睦而有行却不显名的情形。

题面符号　𝔹 两种家庭情形 · D 六亲不和 · C 有孝慈之行 · M 孝慈之名显出

R01-014　一致　两种情形均有孝慈之行，显名与失和逐项等价，另列失和显名与和睦不显名两例。

R11-089　一致　两种家庭都有孝慈之行，显名与失和逐一等价。失和且显名与不失和有行而未显名各有一例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (D C U T F L : Prop), (D ⟶ F) ⟶ (U ⟶ L) ⟶ (C ⟶ T ⟶ ¬ F ∧ ¬ L) ⟶ (D ∧ U ⟶ F ∧ L) ∧ (C ∧ T ⟶ ¬ F ∧ ¬ L)
~~~

现行回译　按经文，六亲不和、国家昏乱时，孝慈与忠臣之名分别显出。依王弼所补的情形，六亲自和且国家自治时，两者都无从特别指出。

现行符号　D 六亲不和 · C 六亲自和 · U 国家昏乱 · T 国家自治 · F 能特指孝慈 · L 能特指忠臣

**[DDJ-019](../catalog/texts/Daodejing.md#ddj-019)**

~~~text
∃ T P F : 𝔹 ⟶ Prop, (∀ i, T(i)) ∧ (∀ i, F(i) ↔ T(i) ∧ P(i)) ∧ (∃ i, F(i)) ∧ ¬ (∀ i, T(i) ⟶ F(i))
~~~

所读回译　存在两种都接受三条的读法。以接受且有归属为明旨的充要条件，可使一种明旨，另一种虽接受三条却未明旨。

题面符号　𝔹 两种读法 · T 接受三条绝弃 · P 以素朴寡欲为归属 · F 明其旨

R05-051　一致　两种读法都接受三条，明旨等价于接受且有归属，存在明旨者又并非都明旨，故恰好各有一种。

R11-049　一致　两种读法均接受三条，明旨恰等于接受且有归属。有明旨者又非接受者皆明旨，故另一读法未明旨。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (P A S : X ⟶ Prop), (∀ x, ¬ A(x) ⟶ ¬ P(x)) ⟶ (∀ x, A(x) ⟶ S(x)) ⟶ ∀ x, P(x) ⟶ A(x) ∧ S(x)
~~~

现行回译　若未交代三句的所属就看不出其所指，而注文所说的所属是素朴寡欲，则要依此读出三句的所指，须交代其所属并把它们同素朴寡欲连起来。

现行符号　X 解释这三句的读法 · P 读出三句的所指 · A 交代三句的所属 · S 系之于素朴寡欲

**[DDJ-020](../catalog/texts/Daodejing.md#ddj-020)**

~~~text
∃ (s : 𝔹) (P A L : 𝔹 ⟶ Prop), (∃ x, P(x)) ∧ (∀ x, P(x) ⟶ A(x)) ∧ ¬ P(s) ∧ L(s) ∧ ¬ A(s) ∧ ¬ (∀ x, A(x))
~~~

所读回译　可以使众人非空且皆有余，说话者在众人之外，若有所失且未有余，此时「人人都已有余」不成立。

题面符号　𝔹 两个角色 · s 说话者 · P 属于这里说的众人 · A 有余 · L 若有所失

R01-058　一致　众人非空且皆有余，说话者另居群外、若有所失且无余，故两个角色并非全都有余。

R12-044　一致　众人这组非空且全有余，组外说话者若有所失而无余，足以否定全体角色皆有余。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (s : P) (C H A V L : P ⟶ Prop), (∀ p, C(p) ⟶ H(p)) ⟶ (∀ p, H(p) ⟶ A(p)) ⟶ (V(s)) ⟶ (V(s) ⟶ L(s)) ⟶ (∀ p, C(p) ⟶ A(p)) ∧ L(s)
~~~

现行回译　若这里的众人皆有怀有志，充溢于心便是所说的有余，而我无为无欲、由此看来若有所失，则可并说众人皆有余、我独若遗。

现行符号　P 篇中所说的人 · s 自称我者 · C 属于这里的众人 · H 有怀有志 · A 有余 · V 无为无欲 · L 若有所失

**[DDJ-021](../catalog/texts/Daodejing.md#ddj-021)**

~~~text
∃ I T : 𝔹 ⟶ Prop, (∃ x, I(x)) ∧ (∃ y, T(y)) ∧ ¬ (∃ z, I(z) ∧ T(z))
~~~

所读回译　可使其中有象且有物，而没有一个候选者同时满足两项描述。

题面符号　𝔹 两个候选所指 · I 在其中为象 · T 在其中为物

R03-060　一致　象与物各有见证，同时又排除任何共同见证，两个所指自然分开。

R10-109　一致　象、物各有一个候选所指，最后一项排除同一候选兼具两者，恰好保留了两个存在量词的区别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (F V K : X ⟶ Prop) (A : Prop), (∃ x, F(x)) ⟶ (∀ x, F(x) ⟶ V(x) ∧ ¬ K(x)) ⟶ ((∃ x, F(x) ∧ V(x)) ⟶ A) ⟶ A ∧ ∃ x, F(x) ∧ ¬ K(x)
~~~

现行回译　若已有物由此而成，所成可见而物自身不知其所以然，且据王注以可见的所成验其所由，则观者得以知物始，同时有所成之物不自知其所由。

现行符号　X 所成的万物 · F 由之而成 · V 所成可见 · K 该物自知其所以然 · A 观者知万物之始

**[DDJ-024](../catalog/texts/Daodejing.md#ddj-024)**

~~~text
∀ (P : 𝒰) (S M B G : P ⟶ Prop), (∀ p, ¬ S(p) ⟶ M(p)) ⟶ (∀ p, ¬ B(p) ⟶ G(p)) ⟶ (∀ p, S(p) ⟶ ¬ M(p)) ⟶ (∀ p, B(p) ⟶ ¬ G(p)) ⟶ ∀ p, (¬ S(p) ∧ ¬ B(p)) ↔ (M(p) ∧ G(p))
~~~

所读回译　若不自见则明，不自伐则有功，同时自见则不明，自伐则无功，那么同一人不自见且不自伐，当且仅当他明且有功。

题面符号　P 人 · S 自见 · M 明 · B 自伐 · G 有功

R02-050　一致　前提含两项正向和两项否定结果的规则，双条件两边的四个断言都落在同一人身上。

R08-067　一致　四条逐人条件分别给出两项品行与结果的正反约束，双条件两侧各自的两项仍归于同一人。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P T : 𝒰) (G B : P ⟶ T ⟶ Prop) (p : P) (a b : T), (G(p,a)) ⟶ (B(p,b)) ⟶ (∀ x t, B(x,t) ⟶ ¬ G(x,t)) ⟶ G(p,a) ∧ ¬ G(p,b) ∧ a ≠ b
~~~

现行回译　若所举之人原有其功，后来又自伐，且自伐时便不能称有功，则原有功、自伐时无功这两项评价可以分记，其所对应的时机必有别。

现行符号　P 受评者 · T 评价其功的时机 · G(p,t) 此时此人有功 · B(p,t) 此时此人自伐 · p 所举之人 · a 原有功时 · b 自伐时

**[DDJ-025](../catalog/texts/Daodejing.md#ddj-025)**

~~~text
∀ (X : 𝒰) (S C Z : X ⟶ Prop) (d : X), (∀ x, S(x) ⟶ ¬ C(x)) ⟶ (C(d)) ⟶ (Z(d)) ⟶ (∃ x, Z(x) ∧ ¬ S(x)) ∧ ¬ (∀ x, Z(x) ⟶ S(x))
~~~

所读回译　若可用言说规定者非常道，d 是常道且被字为「道」，则有被如此称呼而不可如此规定的对象，因此有此称呼不足以保证可规定。

题面符号　X 所论之道 · S 可用言说规定 · C 是常道 · Z 被字为「道」 · d 本章混成之物

R04-081　一致　d 同时是常道且获此称呼，依首项可排除言说规定，所以存在反例且由称呼到可规定的通则为假。

R07-076　一致　d 兼具常道与被字为道，因而不能由言说规定。它既给出所需实例，也否定有称呼就可规定的通则。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X N : 𝒰) (d : X) (a : N) (F : X ⟶ Prop) (M Z : X ⟶ N ⟶ Prop), (∀ x n, M(x,n) ⟶ F(x)) ⟶ (¬ F(d)) ⟶ (Z(d,a)) ⟶ (∃ n, Z(d,n)) ∧ ¬ (∃ n, M(d,n))
~~~

现行回译　若依形定名须有形可定，混成者无形，又已字之曰道，则它有所字而无从依形定名。

现行符号　X 所称之物 · N 称谓 · d 混成者 · a 道字 · F 有形可定 · M(x,n) 以 n 定 x 之形而名之 · Z(x,n) 以 n 为 x 之字

**[DDJ-027](../catalog/texts/Daodejing.md#ddj-027)**

~~~text
∀ (P : 𝒰) (H V D : Prop) (C T L A : P ⟶ Prop), (¬ H ⟶ ∀ p, ¬ C(p)) ⟶ (¬ V ⟶ ∀ p, ¬ T(p)) ⟶ (¬ D ⟶ ∀ p, ¬ L(p)) ⟶ ((¬ ∃ p, C(p) ∨ T(p)) ⟶ (∀ p, ¬ L(p)) ⟶ ¬ ∃ p, A(p)) ⟶ ¬ H ⟶ ¬ V ⟶ ¬ D ⟶ ¬ ∃ p, A(p)
~~~

所读回译　若不尚贤则民不争，不贵货则民不盗，不展示可欲则民心不乱，并且无人争盗且皆心不乱足以使无人被弃，那么三项措施同时实行足以使无人被弃。

题面符号　P 治下之民 · H 尚贤 · V 贵货 · D 显示可欲 · C 争名 · T 因货为盗 · L 心乱 · A 被弃

R01-047　一致　三项措施各排除一类行为或状态，合用无人争或盗及人人心不乱两个条件，恰推出无人被弃。

R11-062　一致　各措施分别排除争、盗、心乱，第四项把无人争盗及人人心不乱合为充分条件，三措施合用遂无弃民。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (H V D : Prop) (C T L W M A : P ⟶ Prop), (¬ H ⟶ ∀ p, ¬ C(p)) ⟶ (¬ V ⟶ ∀ p, ¬ T(p)) ⟶ (¬ D ⟶ ∀ p, ¬ L(p)) ⟶ ((∀ p, ¬ W(p) ∧ ¬ M(p)) ⟶ ¬ (∃ p, A(p))) ⟶ ¬ H ⟶ ¬ V ⟶ ¬ D ⟶ (∀ p, ¬ W(p) ∧ ¬ M(p)) ⟶ ¬ (∃ p, C(p) ∨ T(p)) ∧ (∀ p, ¬ L(p)) ∧ ¬ (∃ p, A(p))
~~~

现行回译　依第三章前两句，不尚贤、不贵货可得无人因名而争或因货而盗。不见可欲则民心不乱。若再如注所说常使民心无欲无惑，便有无弃人一项。

现行符号　P 百姓 · H 尚贤 · V 贵货 · D 显示可欲 · C 争名 · T 因货而盗 · L 心乱 · W 有欲 · M 有惑 · A 遭弃

**[DDJ-028](../catalog/texts/Daodejing.md#ddj-028)**

~~~text
∀ (M F S D I H L V B U : Prop), (M ∧ F ⟶ S) ⟶ (S ⟶ D ∧ I) ⟶ (H ∧ L ⟶ V) ⟶ (V ⟶ B ∧ U) ⟶ (M ∧ F ⟶ D ∧ I) ∧ (H ∧ L ⟶ B ∧ U)
~~~

所读回译　若知雄守雌可为天下谿，为谿则常德不离而归婴儿，知荣守辱可为天下谷，为谷则常德足而归朴，则两组起点分别足以引出其相应的两项结果。

题面符号　M 知雄 · F 守雌 · S 为天下谿 · D 常德不离 · I 复归婴儿 · H 知荣 · L 守辱 · V 为天下谷 · B 常德足 · U 复归朴

R01-087　一致　以谿为中项得到常德不离与归婴儿，以谷为中项得到常德足与归朴，两条推论合取。

R12-087　一致　知雄守雌经谿得德不离和归婴儿，知荣守辱经谷得德足和归朴，两个条件句各带两项结论。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (a b c : X) (R S V D T F I U P : X ⟶ Prop), (R(a) ∧ S(b) ∧ V(c)) ⟶ (∀ x, R(x) ⟶ D(x) ∧ I(x)) ⟶ (∀ x, S(x) ⟶ T(x) ∧ U(x)) ⟶ (∀ x, V(x) ⟶ F(x) ∧ P(x)) ⟶ (D(a) ∧ I(a)) ∧ (T(b) ∧ U(b)) ∧ (F(c) ∧ P(c))
~~~

现行回译　若三种知守之行分别使人为天下谿、式、谷，并各有经文所说的两项结果，则知雄守雌有常德不离、复归婴儿，知白守黑有常德不忒、复归无极，知荣守辱有常德乃足、复归朴。

现行符号　X 章中三种知守之行 · a 知雄守雌 · b 知白守黑 · c 知荣守辱 · R 谿 · S 式 · V 谷 · D 不离 · T 不忒 · F 乃足 · I 归婴儿 · U 归无极 · P 归朴

**[DDJ-032](../catalog/texts/Daodejing.md#ddj-032)**

~~~text
∃ N O K D : 𝔹 ⟶ Prop, (∀ i, N(i) ⟶ O(i)) ∧ (∀ i, K(i) ⟶ ¬ D(i)) ∧ (∃ i, N(i) ∧ K(i)) ∧ ∃ j, N(j) ∧ O(j) ∧ ¬ K(j) ∧ D(j)
~~~

所读回译　可以使立名后都应知止，实际知止都免于危险，同时既有立名后知止的情形，也有立名后当止而未止且陷入危险的情形。

题面符号　𝔹 两种立制情形 · N 已有名分 · O 应当知止 · K 实际知止 · D 陷于危险

R02-033　一致　两项通则在两种情形下都成立，其中一例立名且知止，另一例立名应止却未止而遇险。

R12-074　一致　两个普遍条件分属应当知止和实际知止，另有立名而知止、立名当止却未止并遇险的两种实例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (B N O K D : X ⟶ Prop), (∀ x, B(x) ⟶ N(x)) ⟶ (∀ x, N(x) ⟶ O(x)) ⟶ (∀ x, K(x) ⟶ ¬ D(x)) ⟶ ∀ x, B(x) ⟶ N(x) ∧ O(x) ∧ (K(x) ⟶ ¬ D(x))
~~~

现行回译　若立官长时已立名分，既有名分便应知止，实际知止便能免殆，则立官长时已有名分，也已有知止的要求。一旦行之便能免殆。

现行符号　X 立制的情形 · B 开始立官长 · N 已立名分 · O 应知止 · K 实际知止 · D 有殆

**[DDJ-033](../catalog/texts/Daodejing.md#ddj-033)**

~~~text
∃ (K : 𝔹 ⟶ 𝔹 ⟶ Prop) (W M : 𝔹 ⟶ Prop), (∀ x y, x ≠ y ⟶ K(x,y) ⟶ W(x)) ∧ (∀ x, K(x,x) ⟶ M(x)) ∧ ∃ x y, x ≠ y ∧ K(x,y) ∧ W(x) ∧ ¬ K(x,x) ∧ ¬ M(x)
~~~

所读回译　可以使凡知他人者智，凡自知者明，同时有一人知他人而智，却不自知且不明。因此两句合起来仍容许智而未明。

题面符号　𝔹 两人 · K(x,y) 甲知乙 · W 智 · M 明

R03-070　一致　在两个通则同时成立时，见证人 x 知异于己的 y，且 x 本人兼有智、不自知和不明。

R10-101　一致　知他人得智，自知得明。所举的人与他所知的人相异，且本人智而不自知、不明，符合两条通则。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (K : P ⟶ P ⟶ Prop) (W M A S L : P ⟶ Prop), (∀ p q, p ≠ q ⟶ K(p,q) ⟶ W(p)) ⟶ (∀ p, K(p,p) ⟶ M(p)) ⟶ (∀ p, M(p) ⟶ A(p) ⟶ S(p)) ⟶ (∀ p, S(p) ⟶ L(p)) ⟶ ∀ p, ((∃ q, p ≠ q ∧ K(p,q)) ⟶ W(p)) ∧ (K(p,p) ⟶ A(p) ⟶ M(p) ∧ S(p) ∧ L(p))
~~~

现行回译　依前两句，知他人可称智，自知可称明。若又以自察之明量力而行能不失其所，不失其所能久，则自知且量力而行者有明、不失其所并能久。

现行符号　P 人 · K(p,q) p 知 q · W 智 · M 明 · A 量力而行 · S 不失其所 · L 久

**[DDJ-034](../catalog/texts/Daodejing.md#ddj-034)**

~~~text
∀ (X : 𝒰) (N R M : X ⟶ Prop) (D S G : Prop), (∀ x, N(x) ∧ R(x) ∧ ¬ M(x)) ⟶ (¬ D) ⟶ ((∀ x, N(x)) ⟶ (∀ x, ¬ M(x)) ⟶ ¬ D ⟶ S) ⟶ ((∀ x, R(x)) ⟶ (∀ x, ¬ M(x)) ⟶ G) ⟶ S ∧ G
~~~

所读回译　若道衣养万物，万物皆归之，且道无欲并对所有物都不为主，而衣养、不为主与无欲足以名小，归之与不为主足以名大，则两个名称均可用。

题面符号　X 万物 · N 道衣养该物 · R 该物归道 · M 道对该物为主 · D 道有欲 · S 可名小 · G 可名大

R01-069　一致　衣养、归之、不为主均遍及万物，无欲单列。名小用衣养和无欲，名大用归之，两者共用不为主。

R09-022　一致　衣养、归之和不为主均遍及万物。无欲只加入名小的条件，两组条件各得一名，最后合取。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (N R M P : X ⟶ Prop) (Q S G : Prop), (∀ x, N(x) ∧ R(x) ∧ ¬ M(x)) ⟶ (Q ⟶ ∀ x, P(x)) ⟶ ((∀ x, N(x) ∧ ¬ M(x) ∧ P(x)) ⟶ S) ⟶ ((∀ x, R(x) ∧ ¬ M(x)) ⟶ G) ⟶ Q ⟶ S ∧ G
~~~

现行回译　若道衣养万物，万物皆归之，道亦不为主，则在天下常无欲而万物各得其所时，依注既可从衣养而若无所施称小，又可从万物归之以生称大。

现行符号　X 万物 · N 道衣养该物 · R 该物归道 · M 道为该物之主 · P 该物各得其所 · Q 天下常无欲 · S 可名小 · G 可名大

**[DDJ-035](../catalog/texts/Daodejing.md#ddj-035)**

~~~text
∀ (X : 𝒰) (d : X) (S H U : X ⟶ Prop), (¬ S(d)) ⟶ (¬ H(d)) ⟶ (U(d)) ⟶ ¬ (∀ x, U(x) ⟶ S(x) ∨ H(x))
~~~

所读回译　若道不足见、不足闻，用之又不尽，则「凡用之不尽者都足以见或足以闻」被道这一例推翻。

题面符号　X 所论对象 · d 道 · S 足以见 · H 足以闻 · U 用而不尽

R04-056　一致　道有用不尽的性质，同时不满足见、闻任一项，足以否定以二者析取为后件的全称式。

R07-047　一致　道同时满足用不尽、不足见和不足闻，故它本身就是推翻见闻析取的见证。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (d : X) (T V H U : X ⟶ Prop), (T(d)) ⟶ (T(d) ⟶ ¬ V(d) ∧ ¬ H(d)) ⟶ (U(d)) ⟶ ∃ x, T(x) ∧ ¬ V(x) ∧ ¬ H(x) ∧ U(x)
~~~

现行回译　若道之出言淡然，在王注所说的意思下不足以悦目娱耳，而用又不可穷尽，便有同一例兼具味淡、视听不足以悦人、用之不尽三层。

现行符号　X 所说之物 · d 道 · T 出言淡乎无味 · V 足以悦目 · H 足以娱耳 · U 用之不尽

**[DDJ-036](../catalog/texts/Daodejing.md#ddj-036)**

~~~text
∀ (W E : ℕ ⟶ Prop), (∀ n, W(n) ⟶ ∃ m, m < n ∧ E(m)) ⟶ ¬ W(0) ∧ ∀ n, (∀ m, m < n ⟶ ¬ E(m)) ⟶ ¬ W(n)
~~~

所读回译　若每一次歙之前都须有较早的张，则首步不能直接施行歙。此后任一步若之前都没有张，也不能在该步按此法施行歙。

题面符号　n、m 行动次序 · W(n) 第 n 步按此法施行收敛之举 · E(m) 第 m 步先予扩张

R05-055　一致　张必须严格早于歙，故零步不得歙，任一步若所有更早步骤均无张也不得歙。

R10-012　一致　张须严格早于歙，故零步不能歙。其余任一步只要此前全无张，该步也不能歙。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (E : 𝒰) (W G F R C : E ⟶ Prop), (∀ e, W(e) ⟶ G(e)) ⟶ (∀ e, G(e) ⟶ F(e)) ⟶ (∀ e, F(e) ⟶ R(e) ⟶ C(e)) ⟶ ∀ e, W(e) ⟶ G(e) ∧ F(e) ∧ (R(e) ⟶ C(e))
~~~

现行回译　依经注所说的做法，将欲歙之则先足其张，使求张者已足。此后若他又求张，就有众人起来敛之。

现行符号　E 依此法处置强梁的事例 · W 将欲歙之 · G 先足其张 · F 求张者已足 · R 已足后又求张 · C 众人敛之

**[DDJ-038](../catalog/texts/Daodejing.md#ddj-038)**

~~~text
∀ (P : 𝒰) (H T V : P ⟶ Prop), (∃ p, H(p)) ⟶ (∀ p, H(p) ⟶ ¬ T(p)) ⟶ (∀ p, H(p) ⟶ ¬ T(p) ⟶ V(p)) ⟶ (∃ p, V(p) ∧ ¬ T(p)) ∧ ¬ (∀ p, T(p) ↔ V(p))
~~~

所读回译　若存在上德之人，上德者不执其德，且上德者如此不执便有德，就有人有德而不执其德。因此「执其德」与「有德」不能对每个人都等值。

题面符号　P 人 · H 居上德 · T 以自身之德为可执持者 · V 有德

R03-002　一致　同一名上德者有德而不执，既见证第一项，也使「执其德」和「有德」在他身上取值不同。

R08-075　一致　确有上德者，由其不执而得有德，故同一见证既有德又不执，足以否定二者处处等值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (H T V F N : P ⟶ Prop), (∀ p, H(p) ⟶ ¬ T(p)) ⟶ (∀ p, H(p) ⟶ ¬ T(p) ⟶ V(p) ∧ F(p)) ⟶ (∀ p, H(p) ⟶ F(p) ⟶ ¬ N(p)) ⟶ ∀ p, H(p) ⟶ ¬ T(p) ∧ V(p) ∧ ¬ N(p)
~~~

现行回译　若上德者不执己德，由此能有德而不求自得、不为自成，且如此便无德名，则上德者不执其德，有德而无德名。

现行符号　P 人 · H 居上德 · T 执己之德 · V 有德 · F 不求而得、不为而成 · N 有德名

**[DDJ-039](../catalog/texts/Daodejing.md#ddj-039)**

~~~text
∃ C R : 𝔹 ⟶ Prop, (∀ w, ¬ C(w)) ∧ (∃ w, R(w)) ∧ (∃ w, ¬ R(w)) ∧ ¬ (∀ w, ¬ C(w) ⟶ R(w))
~~~

所读回译　可在每一种后续情形中都失去得清的根据，其中一种破裂、另一种不裂。这时「凡失其根据必裂」不成立。

题面符号　𝔹 两种后续情形 · C 天仍有取得清明的根据 · R 天裂 · ∃ 一种可能 · ∀ 所有列入的可能

R04-034　一致　两种情形都无清明根据，裂与不裂各有见证，后者同时否定失据必裂的全称式。

R11-057　一致　两种后续均失去根据，破裂与不裂各有一例，后者直接否定失据必裂的全称断言。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (O S C L R : Prop), (O ⟶ C) ⟶ (S ⟶ L) ⟶ (L ⟶ R) ⟶ (O ⟶ C) ∧ (S ⟶ L ∧ R)
~~~

现行回译　守一则清不失。若舍一而专用已得之清便失其母，失其所由清就有裂之忧，则用清一支同时说到所失的根本与由此而起的忧患。

现行符号　O 守一 · S 舍一而专用已得之清 · C 清不失 · L 失其所由清 · R 有天裂之忧

**[DDJ-040](../catalog/texts/Daodejing.md#ddj-040)**

~~~text
∀ (X : 𝒰) (T : X ⟶ Prop) (b n : X) (G : X ⟶ X ⟶ Prop), (∀ x, T(x) ⟶ G(x,b)) ⟶ (G(b,n)) ⟶ (∀ x, T(x) ⟶ ∃ y, G(x,y) ∧ G(y,n)) ∧ (∃ R : ℕ ⟶ ℕ ⟶ Prop, R(2,1) ∧ R(1,0) ∧ ¬ R(2,0))
~~~

所读回译　若万物各直接生于有，有直接生于无，则每一物经某个中介上溯至无。另有一个模型使物直接生于有、有直接生于无，物却不直接生于无。

题面符号　X 关系项 · T 万物中的一物 · b 有 · n 无 · G(x,y) 甲直接生于乙 · R 反例中的直接关系，2、1、0 代表物、有、无

R01-066　一致　结论先逐物给出通到无的两步关系，再另取自然数关系保留两步而排除从物到无的直接一步。

R11-045　一致　直接生于的方向从物到有再到无。另取关系只需保留两步并否定物直接生于无，未混入原关系的全称结论。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (T : X ⟶ Prop) (b n : X) (G : X ⟶ X ⟶ Prop), (∀ x, T(x) ⟶ G(x,b)) ⟶ (G(b,n)) ⟶ ∃ y, G(y,n) ∧ ∀ x, T(x) ⟶ G(x,y)
~~~

现行回译　若万物各生于有，有生于无，则可以给万物指出同一项，它生于无，万物又各生于它。这个承接者就是有。

现行符号　X 所论各项 · T 属于万物 · b 有 · n 无 · G(x,y) x 生于 y

**[DDJ-041](../catalog/texts/Daodejing.md#ddj-041)**

~~~text
∃ D L : 𝔹 ⟶ Prop, (∀ x, ¬ L(x) ⟶ ¬ D(x)) ∧ (∃ x, D(x)) ∧ ∃ x, L(x) ∧ ¬ D(x)
~~~

所读回译　存在一种情形，凡未引起下士发笑的所闻都不足以为道。在这个模型中确有足以为道的所闻，也有引人发笑却不足以为道的所闻。

题面符号　𝔹 代两种所闻 · D 足以为道 · L 下士闻后发笑

R05-032　一致　「不笑便不足为道」之外还要有足为道的实例和发笑却不足为道的实例，两个见证均在同一安排中。

R08-072　一致　未笑便不足为道，同时分别存在足为道的所闻和虽笑却不足为道的所闻，两项见证都保留。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (D U M L : X ⟶ Prop), (∀ x, D(x) ⟶ U(x)) ⟶ (∀ x, D(x) ⟶ M(x)) ⟶ (∀ x, ¬ L(x) ⟶ ¬ D(x)) ⟶ ∀ x, D(x) ⟶ U(x) ∧ M(x) ∧ L(x)
~~~

现行回译　若上士闻道则勤行，中士闻道则若存若亡，下士听后若不笑便不足以为道，则同一足以称道的言说传到三者那里，依次有勤行、若存若亡、大笑三种反应。

现行符号　X 三者所闻的言说 · D 足以称为道 · U 上士勤行 · M 中士若存若亡 · L 下士大笑

**[DDJ-043](../catalog/texts/Daodejing.md#ddj-043)**

~~~text
∀ (X : 𝒰) (I G : X ⟶ Prop) (B : Prop), (∃ x, I(x) ∧ ¬ G(x)) ⟶ ((∃ x, I(x) ∧ ¬ G(x)) ⟶ B) ⟶ ¬ (∀ x, I(x) ⟶ G(x)) ∧ B
~~~

所读回译　若「无有」能进入某处，那里又没有空隙，且这类事例足以说明无为有益，那么有隙并非能入的必要条件，无为有益的判断也成立。

题面符号　X 所入之处 · I 无有能入 · G 有间隙 · B 无为有益

R04-049　一致　能入和无隙落在同一处，故能入不必有隙。另凭所给的充分条件将无为有益也列入结论。

R12-084　一致　能入而无隙须在同一处成立，该例既反驳有隙是必要条件，又依第二个前提推出无为有益。

现行回译　若「無有」可以进入某一无隙之处，且这样通达足以说明无为有益，则有隙并非能入的必要条件，亦可由此说到无为之益。

**[DDJ-045](../catalog/texts/Daodejing.md#ddj-045)**

~~~text
∀ (X : 𝒰) (A B : X ⟶ Prop) (a : X), A(a) ⟶ ¬ B(a) ⟶ ¬ (∀ x, A(x) ⟶ B(x))
~~~

所读回译　对任一对象，若它看似有缺而功用不衰，就能排除一切看似有缺的东西都功用衰败这一通则。

题面符号　X 所论之物 · A 若有缺 · B 其用衰弊 · a 这里举出的大成之物

R01-051　一致　同一对象既看似有缺又功用不衰，足以否定若有缺者全都功用衰败的通则。

R10-011　一致　同一个 a 看似有缺而功用不衰，足以否定凡看似有缺的东西功用都会衰败这一全称断言。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (D F S A B : X ⟶ Prop), (∀ x, D(x) ⟶ F(x) ∧ ¬ S(x)) ⟶ (∀ x, F(x) ⟶ ¬ S(x) ⟶ A(x)) ⟶ (∀ x, D(x) ⟶ ¬ B(x)) ⟶ ∀ x, D(x) ⟶ A(x) ∧ ¬ B(x)
~~~

现行回译　若大成随物而成、不止于一象，因此看来若有欠缺，而大成的用又不弊，则大成兼有若缺的外观与不弊的用处。

现行符号　X 所论的成就 · D 大成 · F 随物而成 · S 只成一种定象 · A 看来若缺 · B 用有弊

**[DDJ-046](../catalog/texts/Daodejing.md#ddj-046)**

~~~text
∀ (X : 𝒰) (D F W : X ⟶ Prop), (∀ x, D(x) ⟶ F(x)) ⟶ (∀ x, ¬ D(x) ⟶ W(x)) ⟶ ∀ x, (¬ F(x) ⟶ W(x)) ∧ (¬ W(x) ⟶ F(x))
~~~

所读回译　若有道即退马治田、无道即郊生戎马，则每一时局中，未退马治田可推出郊生戎马，未郊生戎马可推出退马治田。

题面符号　X 时局 · D 天下有道 · F 走马退归治田 · W 郊外繁育戎马

R03-078　一致　两个推断都在同一时局中成立，分别以未退马和未郊生戎马为条件，推出另一件事。

R12-030　一致　逐一固定时局，两条结论分别从未退马推得郊生戎马、从未郊生戎马推得退马。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (D S E F G W : X ⟶ Prop), (∀ x, D(x) ⟶ S(x) ∧ ¬ E(x)) ⟶ (∀ x, S(x) ⟶ ¬ E(x) ⟶ F(x)) ⟶ (∀ x, ¬ D(x) ⟶ G(x) ∧ E(x)) ⟶ (∀ x, G(x) ⟶ E(x) ⟶ W(x)) ⟶ ∀ x, (D(x) ⟶ F(x)) ∧ (¬ D(x) ⟶ W(x))
~~~

现行回译　若有道则知足知止而无求于外，因而退马治田，无道则贪欲无厌而求于外，因而戎马生郊，由此可分别得到经文所写有道、无道时的马事。

现行符号　X 天下的时局 · D 有道 · S 知足知止 · E 求于外 · F 退走马治田 · G 贪欲无厌 · W 戎马生于郊

**[DDJ-047](../catalog/texts/Daodejing.md#ddj-047)**

~~~text
∀ (X : 𝒰) (F K : X ⟶ X ⟶ Prop), (∀ a b, F(a,b) ⟶ K(a,b)) ⟶ (∀ a b, K(a,b) ⟶ ¬ K(b,a)) ⟶ ∀ a b, F(a,b) ⟶ K(a,b) ∧ a ≠ b ∧ ¬ K(b,a)
~~~

所读回译　若每次走得更远都所知更少，且较少关系不对称，则只要一处比另一处远，两处就有别，远处所知较少，近处不会反而所知更少。

题面符号　X 同一求者在外求过程中的位置 · F 比另一处更远 · K 比另一处所知更少

R06-050　一致　由远处所知更少及较少关系的不对称性，得两处有别并排除近处反而所知更少。

R11-010　一致　从更远推出所知更少，再由不对称排除两处相同及反向较少，三项结论齐全。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P X : 𝒰) (K S : P ⟶ Prop) (F : X ⟶ X ⟶ Prop) (L : P ⟶ X ⟶ X ⟶ Prop), (∀ p, ¬ K(p) ⟶ S(p) ⟶ ∀ a b, F(a,b) ⟶ L(p,a,b)) ⟶ (∀ p a b, L(p,a,b) ⟶ ¬ L(p,b,a)) ⟶ ∀ p, ¬ K(p) ⟶ S(p) ⟶ ∀ a b, F(a,b) ⟶ L(p,a,b) ∧ ¬ L(p,b,a)
~~~

现行回译　若未识所宗而外求于众者出愈远则知愈少，又把较少理解为严格比较，则在这种追求中，所至较远处所得较少，反向的较少关系便不能成立。

现行符号　P 外求者 · X 同次追求所到各处 · K 已知所宗 · S 向众处求 · F(a,b) 到 a 比到 b 远 · L(p,a,b) p 到 a 时比到 b 时所知少

**[DDJ-048](../catalog/texts/Daodejing.md#ddj-048)**

~~~text
∀ (r : ℕ ⟶ ℕ) (W D : ℕ ⟶ Prop), (∀ n, ¬ W(n) ⟶ r(n + 1) < r(n)) ⟶ (∀ n, W(n) ⟶ D(n)) ⟶ ∃ n, W(n) ∧ D(n)
~~~

所读回译　任给等级序列，若每逢尚未达到无为，下一步所余造作的等级就更低，且无为时事皆得成，则至少有一步同时无为而事皆得成。

题面符号　ℕ 标记步骤 · r 每步所余造作的自然数等级 · W 达到无为 · D 此步应成之事皆得成

R05-024　一致　未达无为时下一步的自然数等级严格下降，无为即事成，结论要求二者在同一步同时成立。

R09-038　一致　等级为自然数，未达无为便逐步严格下降，故须有达到的一步。第二前提给出同一步的事皆得成。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X T A : 𝒰) (R : X ⟶ Prop) (W : X ⟶ T ⟶ Prop) (D : X ⟶ T ⟶ A ⟶ Prop), (∀ x, R(x) ⟶ ∃ t, W(x,t)) ⟶ (∀ x t, W(x,t) ⟶ ∀ a, D(x,t,a)) ⟶ ∀ x, R(x) ⟶ ∃ t, W(x,t) ∧ ∀ a, D(x,t,a)
~~~

现行回译　若为道者损之又损能至于无为，而在无为之时当成之事无不得成，那么在这样减损的历程中，有到达无为的阶段，所说的诸事也在这一阶段无不得成。

现行符号　X 为道者的历程 · T 其间的阶段 · R 损之又损 · W 至于无为 · A 所论诸事 · D 其事得成

**[DDJ-051](../catalog/texts/Daodejing.md#ddj-051)**

~~~text
∀ (X : 𝒰) (b n f c : X ⟶ ℕ), (∀ x, b(x) < n(x)) ⟶ (∀ x, n(x) < f(x)) ⟶ (∀ x, f(x) < c(x)) ⟶ ∀ x, (∃ i j, b(x) < i ∧ i < j ∧ j < c(x)) ∧ b(x) + 3 ≤ c(x)
~~~

所读回译　若每一物都是生而后畜、畜而后形、形而后成，则对每一物，生与成之间至少有两个依次排列的位置，首末相差至少三。

题面符号　X 各物 · b n f c 分别给出该物生、畜、形、成所在的次序位置

R03-090　一致　每一物的畜、形位置就是两个有序中间点，三个严格的自然数间隔合起来至少为三。

R11-004　一致　对同一物可取畜、形为两个中间位置，三次严格递增又保证首末至少相差三。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X T Y : 𝒰) (L : T ⟶ T ⟶ Prop) (b n f c : X ⟶ T) (A B F C R : X ⟶ Y ⟶ Prop) (d e m s : Y), (∀ x, L(b(x),n(x)) ∧ L(n(x),f(x)) ∧ L(f(x),c(x))) ⟶ (∀ x, A(x,d) ∧ B(x,e) ∧ F(x,m) ∧ C(x,s)) ⟶ (∀ x, (∃ y, C(x,y)) ⟶ R(x,d)) ⟶ ∀ x, (∃ i j, L(b(x),i) ∧ L(i,j) ∧ L(j,c(x))) ∧ A(x,d) ∧ B(x,e) ∧ F(x,m) ∧ C(x,s) ∧ R(x,d)
~~~

现行回译　若每一物依次生、畜、形、成，四问各以道、德、物、势为答，又按王注把使之成的所由推极至道，则同一物从生到成之间可指出畜与形两步，各步各有所因，就其成追本又至于道。

现行符号　X 各物 · T 先后位置 · Y 所因各项 · L 先于 · b n f c 生畜形成各自的位置 · A 生所由 · B 畜所得 · F 形所由 · C 使之成 · R 推极所由 · d e m s 道德物势

**[DDJ-052](../catalog/texts/Daodejing.md#ddj-052)**

~~~text
(∀ G K R S : Prop, (G ⟶ K) ⟶ (K ∧ R ⟶ S) ⟶ G ∧ R ⟶ S) ∧ (∃ G K R S : Prop, (G ⟶ K) ∧ (K ∧ R ⟶ S) ∧ G ∧ K ∧ ¬ R ∧ ¬ S)
~~~

所读回译　若得母足以知子、知子且复守足以不殆，得母且复守即可不殆。两条规则也容许得母而知子、未复守且不能免殆的情形。

题面符号　G 已得其母 · K 知其子 · R 知子后仍守其母 · S 终身不殆

R04-093　一致　前半给出得母且复守足以不殆的通则，后半另取满足两规则而已知子、未复守、未免殆的情形。

R07-046　一致　得母经知子再与复守合用，足以推出不殆。另例中得母、知子为真，复守与不殆均为假。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (G K R S : Prop), (G ⟶ K) ⟶ (K ⟶ R ⟶ S) ⟶ G ⟶ K ∧ (R ⟶ S)
~~~

现行回译　若得母便能知子，已经知子又复守其母便能终身不殆，则得母可以推出知子，到了这一步还要以复守为条件才沿此推得不殆。

现行符号　G 已得母 · K 知子 · R 知子以后仍守其母 · S 没身不殆

**[DDJ-053](../catalog/texts/Daodejing.md#ddj-053)**

~~~text
∀ (X : 𝒰) (C W E : X ⟶ Prop) (a : X), C(a) ⟶ W(a) ⟶ E(a) ⟶ ¬ (∀ x, C(x) ⟶ ¬ W(x)) ∧ ¬ (∀ x, C(x) ⟶ ¬ E(x))
~~~

所读回译　若同一时局宫室洁好、田荒而仓虚，则无论以宫室洁好担保田不荒，还是担保仓不虚，都有反例。

题面符号　X 时局 · C 宫室洁好 · W 田甚荒芜 · E 仓甚空虚 · a 所描写的时局

R04-060　一致　同一时局 a 的三项事实分别反驳两条保证，公式明确要求两个全称判断都不成立。

R11-017　一致　宫室、田、仓三个判断都落在同一时局 a，足以分别否定由宫室洁好作出的两项担保。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (C W E : Prop), (C) ⟶ (C ⟶ W ∧ E) ⟶ C ∧ W ∧ E
~~~

现行回译　以宫室甚为洁好为所见，依王弼「設一而眾害生」的解释，此时田野甚荒、仓廪甚虚，便有经文并举的三种情形。

现行符号　C 宫室甚为洁好 · W 田野甚为荒芜 · E 仓廪甚为空虚，三项都指本章所写的一时之事

**[DDJ-054](../catalog/texts/Daodejing.md#ddj-054)**

~~~text
∃ P V : 𝔹 ⟶ Prop, (∀ s, P(s) ⟶ V(s)) ∧ P(false) ∧ V(false) ∧ ¬ P(true) ∧ ¬ V(true)
~~~

所读回译　存在一种赋值，两层都符合在该层修便见该层德效的规则，修身且德真，而尚未修于家、德尚未有余。

题面符号　𝔹 中 false 表身、true 表家 · P 在此层面修 · V 此层面相应之德已见，身取真，家取余

R05-011　一致　身、家都服从同层修则见德，身层的两个肯定与家层的两个否定逐一对应。

R12-088　一致　两层均满足修则见德，身层修与德真同在，家层修与德有余同缺，符合指定的真假配列。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (S P H T A : Prop), (S ⟶ T) ⟶ (S ⟶ P ⟶ H) ⟶ (H ⟶ A) ⟶ S ⟶ T ∧ (P ⟶ H ∧ A)
~~~

现行回译　若修身则德真，工夫持续不废会从身推及家，修家则德有余，那么修身得德真以后，工夫继续不废，便可说到修家和德有余。

现行符号　S 修之于身 · P 修之不废 · H 修之于家 · T 德真 · A 德有余

**[DDJ-055](../catalog/texts/Daodejing.md#ddj-055)**

~~~text
∀ (X : 𝒰) (S F : X ⟶ Prop) (a : X), S(a) ⟶ F(a) ⟶ ¬ (∀ x, S(x) ⟶ ¬ F(x))
~~~

所读回译　若这个赤子骨弱筋柔却握得牢，则一切骨弱筋柔者都握不牢的全称命题为假。

题面符号　X 所论的人 · S 骨弱筋柔 · F 握固 · a 章中所举赤子

R04-053　一致　同一赤子兼有骨弱筋柔和握固，正好否定凡骨弱筋柔者都握不牢这条通则。

R11-009　一致　赤子同时满足骨弱筋柔与握固，恰是反驳所有骨弱筋柔者都不握固的同一个见证。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (B T S G : Prop), (B ⟶ T ⟶ S) ⟶ (S ⟶ G) ⟶ B ∧ T ⟶ S ∧ G
~~~

现行回译　若以骨弱、筋柔说明此处的柔弱，依王弼又以柔弱解释握能周固，则这一赤子的骨弱筋柔可以接到柔弱而握固。

现行符号　B 所举赤子骨弱 · T 筋柔 · S 由此所说的柔弱 · G 握能周固

**[DDJ-056](../catalog/texts/Daodejing.md#ddj-056)**

~~~text
(∀ (X : 𝒰) (K S : X ⟶ Prop), (∀ x, K(x) ⟶ ¬ S(x)) ↔ (∀ x, S(x) ⟶ ¬ K(x))) ∧ (∃ K S : 𝔹 ⟶ Prop, (∀ x, K(x) ⟶ ¬ S(x)) ∧ (∀ x, S(x) ⟶ ¬ K(x)) ∧ (∃ x, K(x)) ∧ ∃ x, ¬ K(x) ∧ ¬ S(x))
~~~

所读回译　任意同域的知与言，知者不言等价于言者不知。存在两人满足两句，其中有人知，另有人二者皆无。

题面符号　X 同一语境中的人 · K 知 · S 言 · 反模型用 𝔹 代两人

R03-093　一致　先对同域的任意知言谓词断定两句等价，再以两人分别见证有知与既不知也不言。

R12-080　一致　知言互斥的两种表述对任意域等价，另在两人域见证一人知、另一人既不知也不言。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (K S : X ⟶ Prop), (∀ x, K(x) ⟶ ¬ S(x)) ↔ (∀ x, S(x) ⟶ ¬ K(x))
~~~

现行回译　在同一语境中，把知与言各按同一含义使用，若凡知者不言就可推出凡言者不知，反向也成立。

现行符号　X 所论之人 · K 知 · S 言

**[DDJ-057](../catalog/texts/Daodejing.md#ddj-057)**

~~~text
∀ (X : 𝒰) (p q : X ⟶ ℕ) (a b : X), p(a) < p(b) ⟶ q(a) < q(b) ⟶ ¬ (∀ i j, p(i) < p(j) ⟶ q(j) < q(i))
~~~

所读回译　若 b 的忌讳比 a 多而民贫也比 a 深，就不能成立一条通则，说可比的任何两局中，忌讳更多的一局民贫总较轻。

题面符号　X 可比时局 · p 忌讳的繁多程度 · q 百姓的贫困程度 · a b 相比较的两局

R06-076　一致　b 的忌讳和民贫程度都严格高于 a，恰好反驳忌讳更多就总是民贫更轻的全称断言。

R10-040　一致　在 a、b 上忌讳和民贫同时增大，恰与被否定的通则在这两局上要求的民贫反向变化相冲突。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (T A W L : X ⟶ Prop) (x : X), (T(x)) ⟶ (T(x) ⟶ A(x)) ⟶ (W(x)) ⟶ (∀ y, W(y) ⟶ ¬ L(y)) ⟶ A(x) ∧ W(x) ∧ ¬ L(x)
~~~

现行回译　若这一次多设忌讳本欲弭贫，经文却说民比先前更贫，又按同一前后比较把弥贫与减贫分开，则此处有弭贫之意、民弥贫之实，未得减贫之效。

现行符号　X 本章所说的施政场合 · T 多设忌讳 · A 本欲弭贫 · W 民较前更贫 · L 贫困减轻 · x 所举时局

**[DDJ-058](../catalog/texts/Daodejing.md#ddj-058)**

~~~text
∃ (R : 𝔹 ⟶ 𝔹 ⟶ Prop) (N : 𝔹 ⟶ 𝔹), R(false,true) ∧ R(true,false) ∧ (∀ x, N(x) = x) ∧ ∃ x y, R(x,y) ∧ N(x) ≠ y
~~~

所读回译　能让两境都潜含另一种走向，同时令每一境下一步仍维持原状，因而至少有一处潜在走向没有在下一步实现。

题面符号　𝔹 代祸、福两种处境 · R 一种处境中含有另一种走向 · N 实际下一步

R04-089　一致　潜在关系含祸福两个相反方向，实际下一步却处处保持原状，故可找出未实现的潜在走向。

R11-014　一致　两个相反方向都在 R 中，实际下一步却处处不变，故至少有一条潜在走向未兑现。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (H F : X ⟶ Prop) (I V : X ⟶ X ⟶ Prop), (∀ h, H(h) ⟶ ∃ f, F(f) ∧ I(f,h)) ⟶ (∀ f, F(f) ⟶ ∃ k, H(k) ∧ V(k,f)) ⟶ ∀ h, H(h) ⟶ ∃ f k, F(f) ∧ I(f,h) ∧ H(k) ∧ V(k,f)
~~~

现行回译　若每一祸各有福倚于其上，每一福又各有祸伏于其中，则从一件祸事可以说到倚于它的福，再说到潜伏于这同一福中的祸。

现行符号　X 所论情形 · H 是祸 · F 是福 · I(x,y) x 倚于 y · V(x,y) x 伏于 y

**[DDJ-059](../catalog/texts/Daodejing.md#ddj-059)**

~~~text
∀ S E D K U C M L : Prop, (S ⟶ E) ⟶ (E ⟶ D) ⟶ (D ⟶ K) ⟶ (K ⟶ U) ⟶ (U ⟶ C) ⟶ (D ⟶ M) ⟶ (M ⟶ L) ⟶ S ⟶ C ∧ L
~~~

所读回译　给定嗇至早服、积德、无不克、莫知其极、可有国的顺推规则，若积德给出安国之本，而有本便可以长久，则嗇可同时导出可以有国和可以长久。

题面符号　S 嗇 · E 早服 · D 重积德 · K 无不克 · U 莫知其极 · C 可以有国 · M 具安国之本 · L 可以长久

R05-106　一致　从嗇经早服到积德后分出两路，一路经无不克、莫知其极到有国，一路经安国之本到长久。

R08-085　一致　从嗇经早服到积德后分两路，一路经无不克、莫知其极到有国，一路经安国之本到长久。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (D N E K U C M L : Prop), (D ⟶ N ⟶ E) ⟶ (D ⟶ K) ⟶ (K ⟶ U) ⟶ (U ⟶ C) ⟶ (M ⟶ L) ⟶ D ⟶ K ∧ U ∧ C ∧ (N ⟶ E) ∧ (M ⟶ L)
~~~

现行回译　重积德可经无不克、莫知其极推到可以有国。再从重积德说到能早服其常，要用到不求锐速这一条件。能否长久则看是否具备安国之本。

现行符号　D 重积德 · N 不求锐速 · E 能早服其常 · K 无不克 · U 莫知其极 · C 可以有国 · M 具安国之本 · L 可以长久

**[DDJ-060](../catalog/texts/Daodejing.md#ddj-060)**

~~~text
∀ (X : 𝒰) (G S : X ⟶ Prop) (V : Prop), V ⟶ (∀ x, ¬ G(x)) ⟶ (∀ x, ¬ S(x)) ⟶ V ∧ ¬ (∃ x, G(x) ∨ S(x))
~~~

所读回译　若鬼神仍有神力且无一人受其伤害，圣人也不伤任何人，则鬼神有神力，同时无人受到鬼神或圣人的伤害。

题面符号　X 人 · G 鬼神伤及此人 · S 圣人伤及此人 · V 鬼神具有神力

R03-046　一致　结论既保留神力，又排除存在任何受到鬼神或圣人任一方伤害的人。

R07-059　一致　结论保留鬼神有神力，并否定存在受两方中任一方所伤的人，各自不伤人的范围均已覆盖。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (D : Prop) (G S : X ⟶ Prop) (K R : Prop), (D ⟶ ∀ x, ¬ G(x)) ⟶ (D ⟶ ∀ x, ¬ S(x)) ⟶ ((∀ x, ¬ G(x)) ⟶ ¬ K) ⟶ ((∀ x, ¬ S(x)) ⟶ ¬ R) ⟶ D ⟶ (∀ x, ¬ G(x) ∧ ¬ S(x)) ∧ ¬ K ∧ ¬ R
~~~

现行回译　依王注，道洽则神与圣人各不伤人。若神不伤人则人不知神之为神，圣人不伤人则人不知圣人之为圣，就可由道洽合得两种不伤和两种不知。

现行符号　X 百姓 · D 道洽于天下 · G 神伤此人 · S 圣人伤此人 · K 人知神之为神 · R 人知圣人之为圣

**[DDJ-061](../catalog/texts/Daodejing.md#ddj-061)**

~~~text
∀ (X : 𝒰) (L A R : X ⟶ X ⟶ Prop) (b s : X), (L(b,s) ⟶ A(s,b)) ⟶ (L(s,b) ⟶ R(b,s)) ⟶ s ≠ b ⟶ L(b,s) ∧ L(s,b) ⟶ ∃ x, x ≠ b ∧ A(x,b) ∧ R(b,x)
~~~

所读回译　若大国处下即小国归附，小国处下即大国接纳，而两国有别且各向对方处下，则大国确有另一国归附于它，并受它接纳。

题面符号　X 国 · L 对另一国处下 · A 归附另一国 · R 接纳另一国 · b 大国 · s 小国

R06-025　一致　大国处下引出小国归附，小国处下引出大国接纳，结论要求归附者与被接纳者是同一国且异于大国。

R07-085　一致　两国互相处下使小国归附并获大国接纳，两个关系由同一异于大国的国家见证。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (b s : X) (L A R : X ⟶ X ⟶ Prop), (L(b,s) ⟶ A(s,b)) ⟶ (L(s,b) ⟶ R(b,s)) ⟶ L(b,s) ∧ L(s,b) ⟶ A(s,b) ∧ R(b,s)
~~~

现行回译　若大国向小国处下就有小国归附它，小国向大国处下就有大国接纳它，则这两国彼此处下时，正是这个小国归附这个大国，这个大国接纳这个小国。

现行符号　X 国家 · b 大国 · s 小国 · L(x,y) x 向 y 处下 · A(x,y) x 归附 y · R(x,y) x 接纳 y

**[DDJ-062](../catalog/texts/Daodejing.md#ddj-062)**

~~~text
∀ (X : 𝒰) (G T P A : X ⟶ Prop), (∀ x, G(x) ⟶ T(x)) ⟶ (∀ x, ¬ G(x) ⟶ P(x)) ⟶ (∀ x, T(x) ⟶ ¬ A(x)) ⟶ (∀ x, P(x) ⟶ ¬ A(x)) ⟶ ∀ x, ¬ A(x)
~~~

所读回译　若善者以道为宝、不善者由道保全，并且以道为宝或由道保全任一项都足以排除弃置的许可，则无人可弃。

题面符号　X 人 · G 善 · T 以道为宝 · P 由道保全 · A 可以弃置此人

R01-015　一致　善与非善分别通向以道为宝和由道保全，两个条件各自都能排除弃置许可。

R07-052　一致　对同一人，善时由以道为宝排除弃置，不善时由保全排除弃置，两种情形都落在无弃置许可上。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (G T U O H F E : P ⟶ Prop), (∀ p, G(p) ⟶ T(p)) ⟶ (∀ p, T(p) ⟶ U(p)) ⟶ (∀ p, ¬ G(p) ⟶ O(p)) ⟶ (∀ p, H(p) ⟶ F(p)) ⟶ (∀ p, ¬ G(p) ⟶ H(p) ⟶ E(p)) ⟶ ∀ p, (G(p) ⟶ U(p)) ∧ (¬ G(p) ⟶ O(p) ∧ (H(p) ⟶ F(p) ∧ E(p)))
~~~

现行回译　若善人宝道以为用，不善人当保道，又按注文以保道为自全、免放的根据，则善人得其用，不善人则有保道之当为，实际保道时可自全而免放。

现行符号　P 人 · G 善 · T 宝道 · U 以道为用 · O 当保道 · H 实际保道 · F 得以自全 · E 免于放逐

**[DDJ-064](../catalog/texts/Daodejing.md#ddj-064)**

~~~text
(∃ W F : Prop, (W ⟶ F) ∧ ¬ W ∧ F) ∧ (∀ W C F : Prop, (¬ W ⟶ C) ⟶ (C ⟶ ¬ F) ⟶ ¬ W ⟶ ¬ F)
~~~

所读回译　存在强为便败这一条件成立、实际未强为而仍失败的赋值。若另有无为即慎终如始及慎终如始便不败两条规则，就能推出无为则不败。

题面符号　W 对该事强为 · F 该事失败 · C 对该事慎终如始

R02-034　一致　前半用未强为仍败的赋值展示可能性，后半另对任意赋值用两条规则推出未强为则不败。

R09-089　一致　前半存在未强为仍失败而合条件的赋值。后半重新全称量化，经慎终如始把无为连接到不败。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (T : 𝒰) (S D : T ⟶ Prop) (C F : Prop), (C ⟶ ∀ t, S(t) ⟶ D(t)) ⟶ (F ⟶ ∃ t, S(t) ∧ ¬ D(t)) ⟶ C ⟶ (∀ t, S(t) ⟶ D(t)) ∧ ¬ F
~~~

现行回译　若慎终如始要求各时遇微都能散之，而此类败事总有一时曾遇微未散，则慎终如始者能一直做到遇微而散，免于这类失察所致的败事。

现行符号　T 从事之初至将成的各时刻 · S 出现细微之患 · D 及时散去 · C 慎终如始 · F 因微患失察而败事

**[DDJ-065](../catalog/texts/Daodejing.md#ddj-065)**

~~~text
∀ (X Y : 𝒰) (K : X ⟶ Prop) (R E : X ⟶ Y ⟶ Prop) (U : X ⟶ Prop), (∀ x, K(x) ⟶ ∃ y, R(x,y) ∧ E(x,y)) ⟶ (∀ x, U(x) ⟶ ∀ y, R(x,y) ⟶ ¬ E(x,y)) ⟶ ¬ (∃ x, K(x) ∧ U(x))
~~~

所读回译　若每种已被识破的防法都有能避开的针对性回应，且无从规避的防法排除一切此类回应，则没有一种防法既已被识破又无从规避。

题面符号　X 防民之术 · Y 回应 · K 民已知其术 · R 针对此术的回应 · E 能避开该术 · U 此术无从规避

R04-096　一致　同一防法若已被识破就有针对且有效的回应，无从规避又逐项否定这种回应，故排除二者兼具。

R09-044　一致　被识破的每一种防法都须有同一个回应既针对它又能避开它，无从规避排除该见证，故两类不相交。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X Y : 𝒰) (K : X ⟶ Prop) (E M : Y ⟶ X ⟶ Prop) (F : X ⟶ Prop), (∀ x, K(x) ⟶ ∃ y, E(y,x) ∧ M(y,x)) ⟶ (∀ x y, E(y,x) ⟶ M(y,x) ⟶ F(x)) ⟶ ∀ x, K(x) ⟶ ∃ y, E(y,x) ∧ M(y,x) ∧ F(x)
~~~

现行回译　若民识破一术后能有相应的避法并为此密用心思，而这样规避又使奸伪滋生，则对每种已知之术，都可说出针对它的规避、所费的机巧与由此加深的奸伪。

现行符号　X 防民之术 · Y 民的应对 · K 民知此术 · E(y,x) 应对 y 能避开防法 x · M(y,x) 为避此术而思虑密巧 · F(x) 此术下奸伪益滋

**[DDJ-066](../catalog/texts/Daodejing.md#ddj-066)**

~~~text
(∀ (X : 𝒰) (U F L B : X ⟶ Prop), (∀ x, U(x) ⟶ L(x)) ⟶ (∀ x, F(x) ⟶ B(x)) ⟶ ∀ x, U(x) ∧ F(x) ⟶ L(x) ∧ B(x)) ∧ (∃ U F L B : Prop, (U ⟶ L) ∧ (F ⟶ B) ∧ U ∧ ¬ F ∧ L ∧ ¬ B)
~~~

所读回译　若欲居民上者应在言辞上谦下，欲居民前者应把自身放在民后，则兼有两种意向者兼有两项要求。也有满足两条规则的赋值，只有上民的意向和言下的要求。

题面符号　X 有志于治者 · U 欲上民 · F 欲先民 · L 应以言下民 · B 应以身后民

R02-080　一致　通则合用时两种意向落在同一人身上，另举的赋值满足两规则且仅有上民及言下两项。

R07-009　一致　两条规则作用于同一人。后半另给 U、L 真且 F、B 假的赋值，仍满足两条蕴涵。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (U F L B A P H D : Prop), (U ⟶ L) ⟶ (F ⟶ B) ⟶ (L ⟶ A ⟶ ¬ H) ⟶ (B ⟶ P ⟶ ¬ D) ⟶ (U ⟶ L ∧ (A ⟶ ¬ H)) ∧ (F ⟶ B ∧ (P ⟶ ¬ D))
~~~

现行回译　若欲上民须以言下之，依此处上民不以为重，欲先民须以身后之，依此处前民不受害，则两种志向各有相应的做法，也各在已经处上、处前时见出民的感受。

现行符号　U 欲上民 · F 欲先民 · L 以言下民 · B 以身后民 · A 已处上 · P 已处前 · H 民觉负重 · D 民受害

**[DDJ-067](../catalog/texts/Daodejing.md#ddj-067)**

~~~text
∀ C V A D : Prop, (C ⟶ V) ⟶ (¬ C ∧ A ⟶ D) ⟶ A ∧ ¬ D ⟶ C ∧ V
~~~

所读回译　若慈足以使人能勇，且不持慈而取勇即取死，那么已取勇而未取死者必持慈，也能勇。

题面符号　C 持慈 · V 能勇 · A 取勇而行 · D 取死

R01-091　一致　取勇而未取死排除不持慈的可能，结合持慈足以能勇，末项同时断定持慈与能勇。

R12-062　一致　取勇而未取死排除不持慈，再由持慈得能勇，中文清楚区分取勇和能勇。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (C M S W H V : Prop), (C ⟶ M) ⟶ (M ⟶ S) ⟶ (M ⟶ S ⟶ W) ⟶ (C ⟶ H) ⟶ (W ⟶ H ⟶ V) ⟶ C ⟶ M ∧ S ∧ W ∧ H ∧ V
~~~

现行回译　若慈使人相互怜惜，由此临难不避，因而战可胜，慈又使守可固，再以战胜、守固说明能勇，则从慈可以逐步说到相慜、不避难、战胜、守固与能勇。

现行符号　C 慈 · M 相慜 · S 临难不避 · W 用于战可胜 · H 用于守可固 · V 能勇

**[DDJ-069](../catalog/texts/Daodejing.md#ddj-069)**

~~~text
∃ (L : 𝔹 ⟶ Prop) (R : 𝔹 ⟶ 𝔹 ⟶ Prop) (F : 𝔹 ⟶ Prop), (∀ x, L(x) ⟶ ∃ y, R(x,y) ∧ F(y)) ∧ L(false) ∧ ¬ F(false)
~~~

所读回译　存在两个局面的模型，凡轻敌之局都可能转入丧宝之局，当前局面已经轻敌却尚未丧宝。

题面符号　𝔹 代两个局面 · L 轻敌 · R 下一步可能转入 · F 已丧宝 · false 当前局面

R06-002　一致　两局中每个轻敌局都可达丧宝局，当前局同时满足轻敌与未丧宝。

R07-084　一致　每个轻敌局面都有可转入的丧宝局面，当前局面轻敌且未丧宝，保留了当前与可能下一步的区分。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (L R B A C S W : X ⟶ Prop), (∀ x, L(x) ⟶ R(x)) ⟶ (∀ x, A(x) ⟶ C(x) ∧ ¬ S(x)) ⟶ (∀ x, B(x) ⟶ C(x) ⟶ ¬ S(x) ⟶ W(x)) ⟶ ∀ x, (L(x) ⟶ R(x)) ∧ (B(x) ∧ A(x) ⟶ C(x) ∧ ¬ S(x) ∧ W(x))
~~~

现行回译　依录文，轻敌就临近丧失三宝。又依末句及其注，若哀使人相惜、不趋利避害，交兵时如此便胜，则交兵而哀者具备这两种举动，因而得胜。

现行符号　X 用兵的情形 · L 轻敌 · R 几丧三宝 · B 两军相当 · A 哀 · C 相惜 · S 趋利避害 · W 胜

**[DDJ-070](../catalog/texts/Daodejing.md#ddj-070)**

~~~text
∀ X : 𝒰, ∃ O K A : 𝔹 ⟶ X ⟶ Prop, (∀ x, O(false,x) ∧ ¬ K(false,x) ∧ ¬ A(false,x)) ∧ (∀ x, ¬ O(true,x) ∧ K(true,x) ∧ A(true,x))
~~~

所读回译　对任何一群听者，都能构造两种情境，当下人人受蔽，既无人能知也无人能行，去蔽后同一群人都能知也能行。

题面符号　X 听者 · 𝔹 代表当下与去蔽两种情境，false 为当下 · O 为躁欲荣利所蔽 · K 能知其言 · A 能行其言

R05-021　一致　先任取听者群，再给两套情境下各人的受蔽、能知、能行取值，去蔽前后三项正好全反转。

R09-066　一致　同一群听者在当下人人受蔽，各自既不能知又不能行。另一情境中人人不再受蔽，知与行都能做到。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (I F E A : Prop) (D R K W : P ⟶ Prop), (I ⟶ E) ⟶ (F ⟶ A) ⟶ (∀ p, D(p) ⟶ ¬ K(p)) ⟶ (∀ p, R(p) ⟶ ¬ W(p)) ⟶ I ⟶ F ⟶ E ∧ A ∧ ((∀ p, D(p)) ⟶ ∀ p, ¬ K(p)) ∧ ((∀ p, R(p)) ⟶ ∀ p, ¬ W(p))
~~~

现行回译　若不出户可知与无为可成分别说明易知、易行，则具备这两项时，可以说其言易知易行。又若躁欲妨知、荣利妨行，则众人都惑于躁欲时莫能知，都迷于荣利时莫能行。

现行符号　P 天下听者 · I 不出户可知 · F 无为可成 · E 言易知 · A 言易行 · D 惑于躁欲 · R 迷于荣利 · K 能知其言 · W 能行其言

**[DDJ-071](../catalog/texts/Daodejing.md#ddj-071)**

~~~text
∀ (X : 𝒰) (K C R B : X ⟶ Prop), (∀ x, B(x) ↔ ¬ K(x) ∧ C(x)) ⟶ (∀ x, R(x) ⟶ ¬ K(x) ∧ ¬ C(x)) ⟶ ∀ x, R(x) ⟶ ¬ K(x) ∧ ¬ B(x)
~~~

所读回译　若这一病恰在无知而自认知，自知不知又意味着确实无知且不自认知，则就每件自知不知之事，当事人既无知又未犯此病。

题面符号　X 所论之事 · K 对该事有知 · C 自认有知 · R 自知在该事上不知 · B 在该事上犯「不知知」之病

R02-086　一致　病的界定是双条件，自知不知只作充分条件，最终在同一事上保留无知并排除犯病。

R12-079　一致　病的条件是无知却自认知，自知不知则无知且不自认知，所以逐事既保留无知又排除此病。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (K C B R S : P ⟶ Prop), (∀ p, ¬ K(p) ∧ C(p) ⟶ B(p)) ⟶ (∀ p, S(p) ⟶ R(p)) ⟶ (∀ p, R(p) ⟶ ¬ B(p)) ⟶ ∀ p, S(p) ⟶ R(p) ∧ ¬ B(p) ∧ (¬ K(p) ⟶ ¬ C(p))
~~~

现行回译　若不知而自认知道便患此病，圣人把这种病当作病，病病者便不病，则圣人能病其病而不患此病，在确实不知的事上也不会自认有知。

现行符号　P 所论之人，固定一件事 · K 对此事有知 · C 自认有知 · B 患所说的病 · R 把此病当作病 · S 圣人

**[DDJ-072](../catalog/texts/Daodejing.md#ddj-072)**

~~~text
∀ (X : 𝒰) (K D L V : X ⟶ Prop) (s : X), K(s) ∧ ¬ D(s) ⟶ L(s) ∧ ¬ V(s) ⟶ ¬ (∀ x, K(x) ⟶ D(x)) ∧ ¬ (∀ x, L(x) ⟶ V(x))
~~~

所读回译　若圣人自知而不自见、自爱而不自贵，则「凡自知必自见」和「凡自爱必自贵」两条通则都被这一例推翻。

题面符号　X 人 · K 自知 · D 显示己知 · L 自爱 · V 自贵 · s 所说的圣人

R04-065　一致　自知而不显己知与自爱而不自贵共用圣人 s，分别推翻两条全称蕴涵。

R12-067　一致　同一位圣人分别以自知不自见、自爱不自贵构成两条全称通则的反例，两个否定均在。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (s : P) (K D W L V : P ⟶ Prop), (K(s) ∧ ¬ D(s)) ⟶ (L(s) ∧ ¬ V(s)) ⟶ (∀ p, W(p) ⟶ D(p)) ⟶ K(s) ∧ ¬ W(s) ∧ L(s) ∧ ¬ V(s)
~~~

现行回译　若圣人自知而不自见，自爱而不自贵，炫耀所知以行威又要先把所知表现出来，则此人能够自知，且不炫耀所知以行威，亦自爱而不自贵。

现行符号　P 所论之人 · s 本章圣人 · K 自知 · D 自见其所知 · W 炫耀所知以行威 · L 自爱 · V 自贵

**[DDJ-073](../catalog/texts/Daodejing.md#ddj-073)**

~~~text
∀ (X : 𝒰) (C A D L : X ⟶ Prop), (∀ x, C(x) ∧ A(x) ⟶ D(x)) ⟶ (∀ x, C(x) ∧ ¬ A(x) ⟶ L(x)) ⟶ (∀ x, D(x) ⟶ ¬ L(x)) ⟶ ∀ x, C(x) ⟶ (A(x) ↔ D(x)) ∧ (¬ A(x) ↔ L(x))
~~~

所读回译　若勇于敢则遭杀、勇于不敢则活，且杀活不能同在，则在每个勇的场合，敢与遭杀互为条件，不敢与得活互为条件。

题面符号　X 行动场合 · C 出于勇 · A 敢于冒进 · D 遭杀 · L 得活

R06-082　一致　在勇这一限制内，敢与遭杀、不敢与得活分别构成双条件，杀活互斥用于反推。

R07-091　一致　勇的限制同时管辖两组等价。杀活互斥使敢与杀、不敢与活各自都可以反推。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (D R C K L F E : X ⟶ Prop), (∀ x, D(x) ∨ R(x) ⟶ C(x)) ⟶ (∀ x, D(x) ⟶ K(x)) ⟶ (∀ x, R(x) ⟶ L(x)) ⟶ (∀ x, K(x) ⟶ F(x)) ⟶ (∀ x, L(x) ⟶ E(x)) ⟶ ∀ x, (D(x) ⟶ C(x) ∧ F(x)) ∧ (R(x) ⟶ C(x) ∧ E(x))
~~~

现行回译　依「俱勇」与王注对杀、活的解释，勇于敢者有勇而不得其死，勇于不敢者也有勇而能齐命。

现行符号　X 施勇的场合 · D 勇于敢 · R 勇于不敢 · C 具勇 · K 杀 · L 活 · F 不得其死 · E 齐命

**[DDJ-075](../catalog/texts/Daodejing.md#ddj-075)**

~~~text
∃ T H O : 𝔹 ⟶ Prop, (∀ x, H(x) ↔ T(x) ∨ O(x)) ∧ (∃ x, T(x) ∧ ¬ O(x) ∧ H(x)) ∧ ∃ y, ¬ T(y) ∧ O(y) ∧ H(y)
~~~

所读回译　可令民饥恰在食税过多或另一因素至少有一项出现时发生。其中一局只具食税过多这一项而民饥，另一局无此项却具另一因素，民仍饥。

题面符号　𝔹 代两个可比时局 · T 在上者食税多 · H 民饥 · O 另一项致饥条件

R03-026　一致　饥与两种条件的析取双向等值，且两个时局各只出现其中一个条件而同样有饥。

R09-081　一致　饥与两因素的析取逐局等价。两局各具其中一项且缺另一项，都饥，互斥的取值也确保两局有别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (U P : 𝒰) (R : U ⟶ P ⟶ Prop) (T A S : U ⟶ Prop) (H D L : P ⟶ Prop), (∀ u p, R(u,p) ⟶ T(u) ⟶ H(p)) ⟶ (∀ u p, R(u,p) ⟶ A(u) ⟶ D(p)) ⟶ (∀ u p, R(u,p) ⟶ S(u) ⟶ L(p)) ⟶ ∀ u p, R(u,p) ⟶ T(u) ∧ A(u) ∧ S(u) ⟶ H(p) ∧ D(p) ∧ L(p)
~~~

现行回译　若食税多使治下百姓饥，有为使民难治，厚求自身之生又使民轻死，则对同一在上者及其百姓，三项做法齐备时，饥、难治、轻死都落在治下百姓身上。

现行符号　U 在上者 · P 百姓群体 · R(u,p) u 居于 p 之上 · T 食税多 · A 多所施为 · S 厚求自身之生 · H 民饥 · D 民难治 · L 民轻死

**[DDJ-077](../catalog/texts/Daodejing.md#ddj-077)**

~~~text
∀ h l m d : ℕ, 0 < d ⟶ l + d ≤ m ⟶ m + d ≤ h ⟶ (h - d - (l + d)) + 2 * d = h - l ∧ h - d - (l + d) < h - l
~~~

所读回译　若移出的量为正，少的一端受补后不高于参照水平，多的一端移出后不低于它，则新差距加上两倍转移量等于旧差距，且新差距严格缩小。

题面符号　h l 两方的量 · m 参照水平 · d 从有余方移给不足方的量，均以自然数表示

R05-060　一致　转移后低端不高于参照量，高端不低于参照量，新差距加两倍转移量等于旧差距且严格小于旧差距。

R12-054　一致　两端转移后仍夹住 m，差距按高端减 d、低端加 d 计算，恰少两个正的 d，故严格缩小。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (E N L B : X ⟶ Prop) (F : X ⟶ X ⟶ Prop), (∀ x, E(x) ⟶ L(x)) ⟶ (∀ x, N(x) ⟶ B(x)) ⟶ (∀ x y, F(x,y) ⟶ N(x) ∧ E(y)) ⟶ ∀ x y, F(x,y) ⟶ B(x) ∧ L(y)
~~~

现行回译　若天之道损有余、补不足，且这里人之道所损的是不足者，所奉的是有余者，则就一次这样的损奉而言，所损者正是天之道所补，所奉者正是天之道所损。

现行符号　X 损补所及 · E 有余 · N 不足 · L 天道损之 · B 天道补之 · F 人道损前者以奉后者

**[DDJ-078](../catalog/texts/Daodejing.md#ddj-078)**

~~~text
∀ (X : 𝒰) (S B : X ⟶ X ⟶ Prop) (w : X), (∀ x, ¬ S(x,w)) ⟶ (∀ x, ¬ B(x,w)) ⟶ (∃ y, S(w,y)) ⟶ (∃ y, S(w,y) ∧ ¬ S(y,w) ∧ ¬ B(y,w)) ∧ ¬ (∀ a b, S(a,b) ⟶ B(b,a))
~~~

所读回译　若没有东西比水更柔弱，也没有东西比水更能攻坚，且至少有一物不及水柔弱，那么至少有一样东西严格不及水柔弱，攻坚也未胜过水，故较柔者攻坚必逊的通则不成立。

题面符号　X 比较对象 · S 比另一物柔弱 · B 比另一物更能攻坚 · w 水

R03-036　一致　以水和那件较不柔弱的东西为同一对，S(水,物) 成立而 B(物,水) 不成立，刚好驳倒通则。

R08-097　一致　所取的同一对象在柔弱上不及水，攻坚也未胜水，因而反驳了较柔者一概在攻坚上逊色的全称式。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (w : X) (S B R : X ⟶ X ⟶ Prop), (∀ x, ¬ S(x,w)) ⟶ (∀ x, ¬ B(x,w)) ⟶ (∀ x, x ≠ w ⟶ ¬ R(x,w)) ⟶ ∀ x, x ≠ w ⟶ ¬ S(x,w) ∧ ¬ B(x,w) ∧ ¬ R(x,w)
~~~

现行回译　若无物比水柔弱，无物在攻坚上胜过水，又依注无别物可代替水的这一用处，则对任一别物，三项比较都可回到同一水上。

现行符号　X 所比的事物 · w 水 · S(x,y) x 比 y 柔弱 · B(x,y) x 在攻坚上胜于 y · R(x,y) x 可取代 y 的此种用处

**[DDJ-079](../catalog/texts/Daodejing.md#ddj-079)**

~~~text
∀ (X Y : 𝒰) (H : X ⟶ Prop) (R : X ⟶ Y ⟶ Prop) (G : X ⟶ Prop), (∀ x, H(x) ⟶ ∃ y, R(x,y)) ⟶ (∀ x, G(x) ⟶ ∀ y, ¬ R(x,y)) ⟶ ∀ x, H(x) ⟶ ¬ G(x)
~~~

所读回译　若每一已和解的大怨仍有当事者心怀余怨，而堪称善的处理不能让任何人有余怨，则这类和解均不能依此标准称善。

题面符号　X 事件 · Y 当事者 · H 已和解大怨 · R 当事者在该事上仍有余怨 · G 这次处理可称善

R02-071　一致　每件已和解之事各有留怨者，与善的标准要求该事无人留怨相冲，故逐事推出非善。

R09-018　一致　余怨见证可随每一件大怨而异。若该次处理称善便排除所有见证，故每次这样的和解均不合标准。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X P : 𝒰) (A H : X ⟶ Prop) (I F R : X ⟶ P ⟶ Prop), (∀ x, A(x) ⟶ H(x) ⟶ ∃ p, I(x,p) ∧ ¬ F(x,p)) ⟶ (∀ x p, I(x,p) ⟶ ¬ F(x,p) ⟶ R(x,p)) ⟶ ∀ x, A(x) ∧ H(x) ⟶ ∃ p, I(x,p) ∧ ¬ F(x,p) ∧ R(x,p)
~~~

现行回译　若大怨已至，虽以德和解，仍有人所受之伤未复，且受伤未复者因而怀怨，则每件这样和解的大怨中，都有仍带伤而怀余怨的人。

现行符号　X 事 · P 所涉之人 · A 大怨已至 · H 以德和解 · I(x,p) p 因此事受伤 · F(x,p) 所受之伤已复 · R(x,p) p 在此事中仍怀余怨

**[DDJ-080](../catalog/texts/Daodejing.md#ddj-080)**

~~~text
∀ (X : 𝒰) (H U : X ⟶ Prop), (∃ x, H(x)) ⟶ ¬ (∃ x, H(x) ∧ U(x)) ⟶ ¬ (∀ x, H(x) ⟶ U(x))
~~~

所读回译　若备有至少一件舟舆，却没有一件备有的舟舆被乘用，就不能说凡备有的舟舆都实际被乘用。

题面符号　X 小国中的交通用具 · H 备有 · U 实际乘用

R05-097　一致　先确保确有舟舆备在，再排除备有而乘用的实例，因而可以否定凡备有者皆乘用的全称命题。

R11-037　一致　至少一件备有保证反例存在，又排除了备有且乘用的交集，故不能全称肯定乘用。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (H N U : X ⟶ Prop), (∃ x, H(x)) ⟶ (∀ x, H(x) ⟶ ¬ N(x)) ⟶ (∀ x, U(x) ⟶ N(x)) ⟶ (∃ x, H(x) ∧ ¬ N(x) ∧ ¬ U(x)) ∧ ¬ (∃ x, H(x) ∧ U(x))
~~~

现行回译　若此国已有舟舆而没有乘用这些舟舆的需要，又按此处有需要才乘用来读，便有备着而用不着、也未乘用的舟舆，且现有的舟舆都没有被乘用。

现行符号　X 此国已有或可有的舟舆 · H 已有此物 · N 有乘用此物的需要 · U 乘用此物

**[LYU-001](../catalog/texts/Analects.md#lyu-001)**

~~~text
∀ (X : 𝒰) (L P : X ⟶ Prop) (Y : Prop), (∀ x, L(x) ⟶ P(x) ⟶ Y) ⟶ (((∃ x, L(x) ∧ P(x)) ⟶ Y) ∧ ∃ l p : 𝔹 ⟶ Prop, ∃ y : Prop, (∃ x, l(x)) ∧ (∃ x, p(x)) ∧ (∀ x, l(x) ⟶ p(x) ⟶ y) ∧ ¬ y)
~~~

所读回译　若同一内容兼有学与习便可悦，那么有一项内容既学又习便可悦。若只说学有其对象、习有其对象，则可让二者各指一项，满足规则却推不出可悦。

题面符号　X 所学内容 · L 此番所学 · P 所时习 · Y 可悦 · 𝔹 中的 l、p、y 作对应检验

R02-054　一致　第一项要求同一内容兼学与习，第二项让两种对象分开仍满足原规则而不可悦。

R09-105　一致　第一项要求学与习有同一个对象。另取两项使学、习各有其对象而无共同见证，满足规则且不可悦。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (L P : X ⟶ Prop) (Y : Prop), (∀ x, L(x) ⟶ P(x) ⟶ Y) ↔ ((∃ x, L(x) ∧ P(x)) ⟶ Y)
~~~

现行回译　逐项说，学过这一项又时习这一项，便可悦。合起来说，只要有所学而又时习所学，便可悦。两种说法相当。

现行符号　X 所学所习的内容 · L 学过 · P 时习 · Y 这一番学与习可悦

**[LYU-002](../catalog/texts/Analects.md#lyu-002)**

~~~text
∀ (P : 𝒰) (F U R : P ⟶ Prop), (¬ ∃ p, ¬ U(p) ∧ R(p)) ⟶ (∀ p, F(p) ∧ R(p) ⟶ F(p) ∧ U(p))
~~~

所读回译　若所见无人既不好犯上又好作乱，则孝弟而好作乱者就全在孝弟而好犯上者之中。

题面符号　P 所观察的人 · F 孝弟 · U 好犯上 · R 好作乱

R01-024　一致　前提排除同一人既作乱又不好犯上，结论在作乱者与犯上者两边都保留孝弟条件。

R08-080　一致　排除不好犯上却好作乱的人后，每个孝弟而好作乱者都好犯上，结论也保留其孝弟。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (F U R : P ⟶ Prop) (few : (P ⟶ Prop) ⟶ Prop), (∀ A B : P ⟶ Prop, (∀ p, A(p) ⟶ B(p)) ⟶ few(B) ⟶ few(A)) ⟶ few(λ p ↦ F(p) ∧ U(p)) ⟶ (¬ ∃ p, ¬ U(p) ∧ R(p)) ⟶ ((∀ p, F(p) ∧ R(p) ⟶ F(p) ∧ U(p)) ∧ few(λ p ↦ F(p) ∧ R(p)))
~~~

现行回译　在同一范围内，若少数人中的任何一部分也算少，孝弟而好犯上者少，又没有不好犯上而好作乱者，则孝弟而好作乱者都在孝弟而好犯上者之内，因而也少。

现行符号　P 所论之人 · F 孝弟 · U 好犯上 · R 好作乱 · few 符合某条件的人少

**[LYU-003](../catalog/texts/Analects.md#lyu-003)**

~~~text
∀ (L S W D : Prop), (L ∧ ¬ S ⟶ W) ⟶ (S ∧ ¬ L ⟶ D) ⟶ (¬ W ∧ ¬ D) ⟶ (L ↔ S)
~~~

所读回译　若学而不思则罔，思而不学则殆，且既不罔也不殆，则学当且仅当思。

题面符号　L 学 · S 思 · W 罔 · D 殆

R01-011　一致　分别排除学而不思和思而不学的后果，末项是学与思的双向条件，并未断言二者实际发生。

R07-075　一致　不罔排除学而不思，不殆排除思而不学，合取两项否定恰给出学与思互相蕴涵。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (L S W D : Prop), ((L ∧ ¬ S ⟶ W) ∧ (S ∧ ¬ L ⟶ D)) ↔ ((L ⟶ ¬ W ⟶ S) ∧ (S ⟶ ¬ D ⟶ L))
~~~

现行回译　学而不思则罔，思而不学则殆。合起来也可以说，在学而不罔时必有思，在思而不殆时必有学。两种说法可以互推。

**[LYU-004](../catalog/texts/Analects.md#lyu-004)**

~~~text
∀ (X : 𝒰) (K A N : X ⟶ Prop), (∀ x, K(x) ⟶ A(x)) ⟶ (∀ x, ¬ K(x) ⟶ N(x)) ⟶ (∀ x, A(x) ⟶ ¬ N(x)) ⟶ (∀ x, (A(x) ↔ K(x)) ∧ (N(x) ↔ ¬ K(x)))
~~~

所读回译　若凡知道的事都自认知道，不知道的事都自认不知，且两种自认不能并存，则对每件事，自认知道当且仅当知道，自认不知当且仅当不知。

题面符号　X 所问之事 · K 知 · A 自认知道 · N 自认不知

R01-070　一致　知与不知各有对应自认，再以两种自认互斥为条件，逐事得到两条双向等价。

R12-077　一致　知道与不知道分别给出对应的自认，互斥条件补足反向推论，逐事得到两组当且仅当。

现行回译　若凡知道的都自认知道，不知道的都自认不知，同一件事上的两种自认又不能并存，则对每件事，自认知道恰在确知之时，自认不知恰在确实不知之时。

现行符号　X 所论的事 · K 知 · A 自认知道 · N 自认不知

**[LYU-005](../catalog/texts/Analects.md#lyu-005)**

~~~text
∀ (R L M : Prop), (¬ R ⟶ ¬ L) ⟶ (¬ R ⟶ ¬ M) ⟶ (L ∨ M) ⟶ (R)
~~~

所读回译　若不仁便不能善用礼，也不能善用乐，且至少一种确能善用，则有仁。

题面符号　R 有仁 · L 能得礼之用 · M 能得乐之用

R05-100　一致　非仁分别排除得礼之用与得乐之用，只需二者至少一个成立，便推出有仁。

R09-034　一致　礼、乐分别受不仁条件约束。任一能善用即排除不仁，无须两者同时可用。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (R L M : Prop), ((¬ R ⟶ ¬ L) ∧ (¬ R ⟶ ¬ M)) ↔ (¬ R ⟶ ¬ (L ∨ M))
~~~

现行回译　不仁便无从善用礼，不仁便无从善用乐。两句合起来，等于说不仁时礼与乐两者都无从善用。

现行符号　R 有仁 · L 能善用礼 · M 能善用乐

**[LYU-006](../catalog/texts/Analects.md#lyu-006)**

~~~text
(∃ C P A : Prop, C ∧ ¬ P ∧ (¬ P ⟶ ¬ A) ∧ ¬ A)
~~~

所读回译　存在祭礼举行而孔子缺席的情形，满足缺席便不算他亲祭，且确实不算他亲祭。

题面符号　C 举行祭礼 · P 孔子亲自参与 · A 这次算作孔子本人的祭

R04-006　一致　同一组赋值兼有举行、缺席及缺席推出不算亲祭，末项还明确否定此次算亲祭。

R09-010　一致　同一赋值中有祭、缺席、缺席则不计为亲祭和实际不计为亲祭四项同时成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P E : 𝒰) (k : P) (held : E ⟶ Prop) (join count : P ⟶ E ⟶ Prop), (∀ e, held(e) ⟶ ¬ join(k,e) ⟶ ¬ count(k,e)) ⟶ (∀ e, held(e) ⟶ count(k,e) ⟶ join(k,e))
~~~

现行回译　若在已举行的祭礼中，孔子没有亲与，在他便如同没有祭，那么在这些祭礼中，凡在他自己算作祭过的，他都亲自参与了。

现行符号　P 人 · E 所论的祭礼 · k 孔子 · held 祭礼举行 · join 某人亲与此祭 · count 此祭在某人自己算作祭过

**[LYU-007](../catalog/texts/Analects.md#lyu-007)**

~~~text
∀ (X : 𝒰) (W D S : X ⟶ Prop), (∀ x, ¬ D(x) ⟶ ¬ S(x)) ⟶ (∃ x, W(x) ∧ ¬ D(x)) ⟶ (¬ ∀ x, W(x) ⟶ S(x))
~~~

所读回译　若凡取得不合道者均不处，又有一项所欲的富贵取得不合道，就无法安处于一切所欲的富贵。

题面符号　X 富贵的具体机会 · W 所欲 · D 取得合道 · S 安处其间

R01-013　一致　同一机会既所欲又取得不合道，依首项不能安处，正可否定所有所欲者均能安处。

R08-088　一致　存在一项所欲却取得不合道的富贵，按前提不能安处该项，恰能否定对一切所欲都安处。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (F W D S : X ⟶ Prop), (∀ x, F(x) ⟶ W(x)) ⟶ (∀ x, F(x) ⟶ ¬ D(x) ⟶ ¬ S(x)) ⟶ (∀ x, F(x) ⟶ W(x) ∧ (S(x) ⟶ D(x)))
~~~

现行回译　若富贵是所欲，得富贵而不合道便不肯安处，那么每一项富贵虽为所欲，肯安处其中仍须取得合道。

现行符号　X 已取得的种种境遇 · F 富贵 · W 所欲 · D 取得合道 · S 安处其中

**[LYU-008](../catalog/texts/Analects.md#lyu-008)**

~~~text
∀ (P : 𝒰) (V E I : P ⟶ Prop), (∀ p, V(p) ⟶ E(p)) ⟶ (∀ p, ¬ V(p) ⟶ I(p)) ⟶ ((∃ p, V(p)) ∧ ∃ q, ¬ V(q)) ⟶ (∃ p q, p ≠ q ∧ E(p) ∧ I(q))
~~~

所读回译　若见贤便思齐、见不贤便内省，且所见兼有二者，就有两个相异的人，一人使我思齐，另一人使我内省。

题面符号　P 所见之人 · V 贤 · E 思与之齐 · I 因之内省

R06-049　一致　所见中贤与不贤分别有人，结论明确要求引起思齐和内省的两个见证相异。

R11-088　一致　贤者与不贤者各有见证且必相异，思齐与内省分别落在这两名所见者上。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (S V B E I : P ⟶ Prop), ((∀ p, S(p) ∧ V(p) ⟶ E(p)) ∧ (∀ p, S(p) ∧ B(p) ⟶ I(p))) ↔ (∀ p, S(p) ⟶ (V(p) ⟶ E(p)) ∧ (B(p) ⟶ I(p)))
~~~

现行回译　见到贤者便思齐，见到不贤者便自省。分说的两句合起来，等价于对每位所见的人，若贤便思与之齐，若不贤便因而自省。

现行符号　P 人 · S 我见到此人 · V 此人贤 · B 此人不贤 · E 我思与之齐 · I 我因见此人而自省

**[LYU-009](../catalog/texts/Analects.md#lyu-009)**

~~~text
∀ (R : Prop), (∃ A K : Prop, A ∧ ¬ K ∧ (K ⟶ R))
~~~

所读回译　对子路是否有仁的任一真值，都可同时保留可任治赋、未确知其仁，以及若确知则确有仁。

题面符号　A 可任治赋 · K 已知其仁 · R 确实有仁

R03-003　一致　先任给仁是否属实，再取 A 真、K 假即可同时保留三项，未把未知当作无仁。

R11-061　一致　先任取确实有仁与否，再允许任治赋与未确知同真，并保留确知蕴涵确有仁这一条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (student : Fin 3 ⟶ P) (suitable : P ⟶ Fin 3 ⟶ Prop) (openRen : P ⟶ Prop), (suitable(student(0),0) ∧ openRen(student(0))) ⟶ (suitable(student(1),1) ∧ openRen(student(1))) ⟶ (suitable(student(2),2) ∧ openRen(student(2))) ⟶ (∀ i, suitable(student(i),i) ∧ openRen(student(i)))
~~~

现行回译　若孔子许由治赋、许求作宰、许赤在朝与宾客言，三次说到仁都答不知，则逐一回看这三答，孔子各许当事人以相应的任事之能，说到他是否仁则暂不作断语。

现行符号　P 人 · Fin 3 依次记答由、求、赤的三段话 · student 各答所论弟子 · suitable 能任该答所举之事，依次为治赋、作宰、在朝与宾客言 · openRen 孔子暂不定其仁

**[LYU-010](../catalog/texts/Analects.md#lyu-010)**

~~~text
(∃ U W A : 𝔹 ⟶ Prop, (∀ x, U(x) ⟶ W(x)) ∧ ∃ x, U(x) ∧ A(x))
~~~

所读回译　存在一种安排，对所有不愿受的待遇都愿不加人，但至少有一项不愿受的待遇已加于人。

题面符号　𝔹 两种待人方式 · U 不愿受 · W 愿不加人 · A 实已加人

R05-045　一致　对所有不愿受的待遇都愿不加人，其中至少一项却已加人，回译分别保留了意愿与实际行为。

R08-051　一致　对每项不愿受的待遇都愿意不加于人，同时至少有一项自己不愿受的待遇实际已加于人。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (a : P) (U W : P ⟶ P ⟶ Prop), ((∀ b, b ≠ a ⟶ U(b,a)) ∧ (∀ c, c ≠ a ⟶ W(a,c))) ↔ (∀ b, b ≠ a ⟶ U(b,a) ∧ W(a,b))
~~~

现行回译　子贡不愿任何他人加诸己，自己又愿对任何他人都无所加。把这两句话连起来，等于逐个说到别人时，子贡既不愿受此人所加，也愿自己无加于此人。

现行符号　P 人 · a 子贡 · U(b,a) 表示 a 不愿 b 加诸己 · W(a,b) 表示 a 愿自己无加于 b

**[LYU-011](../catalog/texts/Analects.md#lyu-011)**

~~~text
∀ (P : 𝒰) (h : P) (L N H : P ⟶ Prop), (L(h) ∧ ¬ N(h)) ⟶ (¬ ∃ x, N(x) ∧ H(x)) ⟶ ((∃ x, L(x) ∧ ¬ N(x)) ∧ ((∀ x, N(x) ⟶ L(x) ⟶ H(x)) ⟶ ¬ ∃ x, N(x) ∧ L(x)))
~~~

所读回译　若颜回好学而今已亡，且孔子未听说尚在的弟子中有人好学，则确有已故的好学弟子。若再假定孔子必然听说每一位尚在的好学弟子，就能推出当下没有这样的弟子。

题面符号　P 弟子 · h 颜回 · L 好学 · N 今仍在 · H 孔子今闻其好学

R06-052　一致　颜回是已故好学者的例子，再假定在世好学者必为孔子所闻，就可从未闻推出没有在世好学者。

R10-073　一致　颜回见证曾有好学而已亡者。由未闻推到尚在者中无人好学，还要另加凡有必闻的条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (h : P) (L A B N H : P ⟶ Prop), (L(h) ∧ ¬ A(h) ∧ ¬ B(h) ∧ ¬ N(h)) ⟶ (¬ ∃ p, N(p) ∧ L(p)) ⟶ (¬ ∃ p, N(p) ∧ H(p)) ⟶ ((∃ p, L(p) ∧ ¬ A(p) ∧ ¬ B(p) ∧ ¬ N(p)) ∧ (∀ p, N(p) ⟶ p ≠ h ∧ ¬ L(p) ∧ ¬ H(p)))
~~~

现行回译　若按孔子所说，颜回好学，不迁怒，不贰过，已去世，如今既没有这样好学的弟子，也不曾听说有，那么回看以往，确有一位好学而不迁怒、不贰过的弟子已经去世。就如今在世的弟子逐个说，都是颜回以外的人，都未能这般好学，孔子也未听说他这般好学。

现行符号　P 弟子 · h 颜回 · L 如颜回这般好学 · A 迁怒 · B 贰过 · N 答哀公时仍在世 · H 孔子听说此人这般好学

**[LYU-012](../catalog/texts/Analects.md#lyu-012)**

~~~text
∀ (R : Prop) (W H : 𝔹 ⟶ Prop), (((R ∧ W(false) ⟶ H(false)) ∧ (R ∧ W(true) ⟶ H(true))) ↔ (∀ a, R ⟶ W(a) ⟶ H(a)))
~~~

所读回译　仁者欲立就助人立、欲达就助人达，这两条合起来等价于对立和达中的每一项，仁者若欲之便助人于该项。

题面符号　R 行仁者 · 𝔹 中 false 为立，true 为达 · W 己欲 · H 助人

R01-090　一致　立与达恰穷尽二值域，两条条件合起来与逐项先给仁、再给己欲而推出助人的形式等价。

R07-054　一致　两条分别以仁者与己欲为联合前件的规则，恰好穷尽立、达两项，合起来等于逐项的全称条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (li da : X) (R : Prop) (W H : X ⟶ Prop), ((R ∧ W(li) ⟶ H(li)) ∧ (R ∧ W(da) ⟶ H(da))) ↔ (∀ x, x = li ∨ x = da ⟶ R ⟶ W(x) ⟶ H(x))
~~~

现行回译　仁者欲立便助人立，欲达便助人达。合起来，等于在立与达这两项中，凡仁者自己愿成就的，他也帮别人去成就。

现行符号　X 所欲达到的事 · li 立 · da 达 · R 行事者是仁者 · W 自己愿成此事 · H 帮助别人达成此事

**[LYU-013](../catalog/texts/Analects.md#lyu-013)**

~~~text
∀ (E T R : Prop), (E) ⟶ (E ⟶ ¬ T ⟶ ¬ R) ⟶ ((R ⟶ T) ∧ ∃ t r : Prop, (¬ t ⟶ ¬ r) ∧ t ∧ ¬ r)
~~~

所读回译　若已经举一隅且不能反推三隅便不再告，那么再告意味着能反推。也有学生反推成功、教者未再告而仍合规则的情形。

题面符号　E 举一隅 · T 能以三隅反 · R 教者再告 · t、r 分别为模型中的 T、R

R03-005　一致　举一隅后再告须能反推，另取能反推却未再告的一例也满足不能反推便不告的规则。

R09-045　一致　已举一隅时，若再告就能反推。另举能反推却未再告的赋值，仍满足不能反推便不再告的规则。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (E : 𝒰) (G T R : E ⟶ Prop), (∀ e, G(e) ⟶ ¬ T(e) ⟶ ¬ R(e)) ↔ (∀ e, G(e) ⟶ R(e) ⟶ T(e))
~~~

现行回译　每次已经举了一隅，若学者未以三隅回应，教者便不再告。这等价于每次举了一隅以后，教者若再告这名学者，学者便已经用三隅回应过。

现行符号　E 一次次施教 · G 已举一隅 · T 学者以三隅回应 · R 教者就此再告这名学者

**[LYU-014](../catalog/texts/Analects.md#lyu-014)**

~~~text
∀ (P : 𝒰) (G F C T : P ⟶ Prop), (∀ x, G(x) ⟶ F(x)) ⟶ (∀ x, ¬ G(x) ⟶ C(x)) ⟶ (∀ x, F(x) ∨ C(x) ⟶ T(x)) ⟶ ((∃ x, G(x)) ∧ ∃ y, ¬ G(y)) ⟶ (∃ x y, x ≠ y ∧ T(x) ∧ T(y) ∧ F(x) ∧ C(y))
~~~

所读回译　若从善、见不善而改，所从所改皆能为师，且两种言行都有，便有两项相异的师资，一项可从，一项可改。

题面符号　P 同行中所观察的言行 · G 善 · F 从之 · C 反求而自改 · T 可为我师的材料

R01-025　一致　善与不善各有实例，必为相异言行。所从与据以自改的两项都落在可为师的范围内。

R12-019　一致　善与不善各有一例，两例必相异，分别可从、可引以自改，且两者均能为师。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (S : Fin 2 ⟶ X ⟶ Prop) (G B F C : X ⟶ Prop) (T : Fin 2 ⟶ Prop), (∃ i x, S(i,x) ∧ (G(x) ∨ B(x))) ⟶ (∀ i x, S(i,x) ⟶ G(x) ⟶ F(x)) ⟶ (∀ i x, S(i,x) ⟶ B(x) ⟶ C(x)) ⟶ (∀ i x, S(i,x) ⟶ F(x) ∨ C(x) ⟶ T(i)) ⟶ (∃ i x, S(i,x) ∧ (F(x) ∨ C(x)) ∧ T(i))
~~~

现行回译　若同行中至少见到一项善或不善的言行，见善我便从之，见不善我便自改，又从之或因之自改都算得师，那么两位同行者中至少有一人，我从他的一项言行得以取法或改过，他便可做我的老师。

现行符号　Fin 2 我以外的两位同行者 · X 言行 · S 见此人有此言行 · G 善 · B 不善 · F 我从之 · C 我因之自改 · T 此人可为我师

**[LYU-015](../catalog/texts/Analects.md#lyu-015)**

~~~text
∀ (B S L D J : Prop), (B ∧ ¬ L ⟶ D) ⟶ (S ∧ ¬ L ⟶ J) ⟶ ((B ∧ ¬ D) ∨ (S ∧ ¬ J) ⟶ L)
~~~

所读回译　若勇而无礼则乱，直而无礼则绞，那么无论是勇而不乱，还是直而不绞，都可推出有礼。

题面符号　B 勇 · S 直 · L 有礼 · D 乱 · J 绞

R06-039　一致　勇且不乱与直且不绞组成析取，两支各自都足以导出有礼。

R08-056　一致　勇而不乱、直而不绞任一情形都排除了无礼。中文保留了两项前件之间的析取。

现行回译　若勇而无礼则乱，直而无礼则绞，那么有勇而不乱，或直而不绞，任一情形都足以推出有礼。

**[LYU-016](../catalog/texts/Analects.md#lyu-016)**

~~~text
∀ (R E H F M : Prop), (R ⟶ H) ⟶ (E ⟶ F) ⟶ (H ∧ F ⟶ M) ⟶ (R ∧ E ⟶ H ∧ F ∧ M)
~~~

所读回译　若担仁使任重、至死方休使道远，并接受任重道远要求弘毅，则担仁且至死方休者任重、道远且须弘毅。

题面符号　R 担仁 · E 至死方休 · H 任重 · F 道远 · M 须弘毅

R04-032　一致　担仁和至死方休各给一项，再由任重、道远共同推出须弘毅，后件三项齐全。

R07-066　一致　两条前提分别得到任重和道远，两者合用又要求弘毅，结论仍保留前两项。

现行回译　若以仁为己任便是任重，至死方休便是道远，而任重道远要求士弘毅，那么士以仁为己任而至死方休，就有任重、道远两层理由要求他弘毅。

现行符号　R 以仁为己任 · E 至死方休 · H 任重 · F 道远 · M 士须弘毅

**[LYU-017](../catalog/texts/Analects.md#lyu-017)**

~~~text
∀ (P : ℕ ⟶ ℕ ⟶ Prop), (∀ n d, P(n,d) ↔ n < n + d) ⟶ ((∀ n, ¬ P(n,0)) ∧ P(0,1) ∧ ¬ ∃ f : ℕ ⟶ Prop, ∀ n d, P(n,d) ↔ f(n))
~~~

所读回译　若前进恰指增加后的数量大于原量，则任一积量上不再加都没有前进，平地上初加一篑便前进，而且只看原量不足以判定这一步是否前进。

题面符号　n 已积篑数 · d 下一步增加量 · P 是否前进

R06-028　一致　追加零时一律不前进，零上加一却前进，最后还排除了仅依原量判定所有增量的函数。

R07-016　一致　d 为零时任意 n 均无进展，原量同为零而增一篑即有进展，故无法只据 n 作判定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (E : 𝒰) (m g : E) (n add : E ⟶ ℕ) (goal : ℕ) (progress : E ⟶ Prop), (∀ e, progress(e) ↔ n(e) < n(e) + add(e)) ⟶ (n(m) + 1 = goal) ⟶ (add(m) = 0) ⟶ (n(g) = 0) ⟶ (add(g) = 1) ⟶ ((n(m) + add(m) < goal ∧ ¬ progress(m)) ∧ (n(g) + add(g) = 1 ∧ progress(g)))
~~~

现行回译　若进指这一步添土后多于原有的量，为山还差一篑而我停手，平地从零起而我倒下一篑，那么为山仍未成，我这一步没有进，平地已添到一篑，我这一步有进。

现行符号　E 所说的场合 · m 为山 · g 平地 · n 已积篑数 · add 我这一步加的篑数 · goal 所需总数 · progress 我这一步有进

**[LYU-018](../catalog/texts/Analects.md#lyu-018)**

~~~text
(∃ O C L : 𝔹 ⟶ 𝔹, (¬ ∃ f : 𝔹 ⟶ 𝔹, ∀ i, f(O(i)) = L(i)) ∧ (∃ f : 𝔹 ⟶ 𝔹, ∀ i, f(C(i)) = L(i)))
~~~

所读回译　可安排寒前、寒时观察及后凋事实，使任何只看寒前观察的函数都无法处处判对，寒时观察却有相应的判别函数。

题面符号　𝔹 两种可能情形 · O 寒前观察 · C 寒时观察 · L 松柏后凋 · f 由观察判别

R04-018　一致　寒前部分否定一个函数能判对所有情形，寒时部分要求存在这样的函数，所判的后凋事实相同。

R10-093　一致　判别函数须在两种情形下都给出正确结果。用寒前观察作输入时不存在这样的函数，改用寒时观察则存在。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (s p : ℕ) (cold : ℕ ⟶ Prop), cold(s) ⟶ (s < p ↔ ∃ t, cold(t) ∧ s ≤ t ∧ t < p)
~~~

现行回译　若用来相比的树在岁寒时开始凋落，那么说松柏比它后凋，等于说在岁寒中有一段时候，这株树已开始凋落，松柏还没有开始凋落。

现行符号　ℕ 依先后排列的时点 · s 所比他木开始凋落之时 · p 松柏开始凋落之时 · cold 属于岁寒时节

**[LYU-019](../catalog/texts/Analects.md#lyu-019)**

~~~text
∀ (X : 𝒰) (h c : X) (S E : X ⟶ Prop), (S(h)) ⟶ (E(c)) ⟶ (¬ (∀ x, S(x) ⟶ ∀ y, ¬ E(y)))
~~~

所读回译　若在乡党似不能言，在宗庙朝廷能言，就能否定“只要某处似不能言便在一切场合都不能善言”。

题面符号　X 场合 · h 乡党 · c 宗庙朝廷 · S 似不能言 · E 善于言说

R01-098　一致　h 提供似不能言的场合，c 提供能言的场合，正好否定从某处似不能言推出所有场合都不善言。

R07-094　一致　乡党提供似不能言的场合，宗庙朝廷另提供能言的场合，正好否定从一处推到所有场合的说法。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P X : 𝒰) (k : P) (h c : X) (S E M : P ⟶ X ⟶ Prop), S(k,h) ⟶ (E(k,c) ∧ M(k,c)) ⟶ (∃ p, S(p,h) ∧ E(p,c) ∧ M(p,c))
~~~

现行回译　若孔子在乡党似不能言，在宗庙朝廷能言而谨慎，那么这些表现可以集于同一人，乡党中似不能言的这位，到了宗庙朝廷能言而谨慎。

现行符号　P 人 · X 场合 · k 孔子 · h 乡党 · c 宗庙朝廷 · S 似不能言 · E 能言 · M 谨慎

**[LYU-020](../catalog/texts/Analects.md#lyu-020)**

~~~text
∀ (X : 𝒰) (m : X) (A U T : X ⟶ Prop), (A(m)) ⟶ (U(m)) ⟶ (∀ x, U(x) ⟶ ¬ T(x)) ⟶ (¬ ∀ x, A(x) ⟶ T(x))
~~~

所读回译　若孔子拜受此药却不敢尝，且不敢尝与敢尝相斥，则并非凡拜受的馈赠都敢尝。

题面符号　X 馈赠 · m 康子所馈之药 · A 拜受 · U 不敢尝 · T 敢尝

R04-108　一致　孔子拜受药 m 却不敢尝，由相斥条件得出他对这件馈赠并非敢尝，足以推翻拜受必敢尝。

R11-096　一致　同一件药被拜受却不敢尝，再用不敢尝排除敢尝，即可反驳所有拜受之物都敢尝。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (m : X) (A U T : X ⟶ Prop), A(m) ⟶ U(m) ⟶ (U(m) ⟶ ¬ T(m)) ⟶ (A(m) ∧ U(m) ∧ ¬ T(m))
~~~

现行回译　若孔子拜受了这份药，自言对它还不了解，又因这一回的未达而不敢尝，那么在同一份药上，既有孔子的拜受，也有他自言还不了解而不敢尝。

现行符号　X 所馈之物 · m 康子所馈之药 · A 孔子拜受 · U 孔子自言未达 · T 孔子自认敢尝

**[LYU-021](../catalog/texts/Analects.md#lyu-021)**

~~~text
∀ (H G L D : Prop), (¬ H ⟶ ¬ G) ⟶ (¬ L ⟶ ¬ D) ⟶ ((G ⟶ H) ∧ (D ⟶ L))
~~~

所读回译　若尚不能事人即不能事鬼，未知生即不知死，则能事鬼者必能事人，知死者必知生。

题面符号　H 能事人 · G 能事鬼 · L 知生 · D 知死

R01-107　一致　两条否定条件各自逆否，方向分别是能事鬼推出能事人、知死推出知生，结论兼有二者。

R12-002　一致　两条否定条件分别给出事鬼须能事人、知死须知生，中文保留了各自的必要条件。

现行回译　若尚不能事人便不能事鬼，未知生便不知死，则能事鬼须能事人，知死须知生。

**[LYU-022](../catalog/texts/Analects.md#lyu-022)**

~~~text
∀ (P : 𝒰) (q y : P) (R B A : P ⟶ Prop), (R(q)) ⟶ (B(y)) ⟶ (R(q) ⟶ A(q)) ⟶ (B(y) ⟶ ¬ A(y)) ⟶ (A(q) ∧ ¬ A(y) ∧ ¬ ∃ answer : Prop, (A(q) ↔ answer) ∧ (A(y) ↔ answer))
~~~

所读回译　若冉求退缩、仲由兼人，孔子因退缩而鼓励冉求即行，因兼人而未鼓励仲由即行，则孔子促求而未促由，两次答复在这一点上无法用同一个判断表示。

题面符号　P 弟子 · q 冉求 · y 仲由 · R 退缩 · B 兼人 · A 得到促其即行的答复

R02-045　一致　两条针对各自性情的条件给出求受促、由未受促，故没有同一命题能与两项答复分别等价。

R08-015　一致　退缩与兼人分别触发对冉求的肯定和对仲由的否定，因而没有同一命题能与这两个答复都等值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (q y : P) (R B A C : P ⟶ Prop), R(q) ⟶ B(y) ⟶ (R(q) ⟶ A(q)) ⟶ (B(y) ⟶ C(y)) ⟶ (C(y) ⟶ ¬ A(y)) ⟶ (A(q) ∧ C(y) ∧ ¬ A(y))
~~~

现行回译　若求退缩，由兼人，孔子因求之退而催他即行，因由之兼人而劝他暂缓，又把劝由暂缓与催由即行看作不能同时成立，则求受劝即行，由受劝暂缓，孔子这次没有催由即行。

现行符号　P 弟子 · q 冉求 · y 仲由 · R 退缩 · B 兼人 · A 受劝即行 · C 受劝暂缓

**[LYU-023](../catalog/texts/Analects.md#lyu-023)**

~~~text
∀ (X : 𝒰) (N F D : Fin 4 ⟶ X ⟶ Prop) (K R : Prop), (∀ m x, N(m,x) ⟶ F(m,x)) ⟶ (∀ m x, F(m,x) ⟶ ¬ D(m,x)) ⟶ ((∀ m x, D(m,x) ⟶ ¬ N(m,x)) ⟶ K) ⟶ (K ⟶ R) ⟶ ((∀ m x, D(m,x) ⟶ ¬ N(m,x)) ∧ R)
~~~

所读回译　若非礼皆应禁、应禁者皆不做，并假定四项所行皆合乎礼便算克己复礼，而克己复礼即可为仁，则四项所行都没有非礼且可称为仁。

题面符号　Fin 4 以 0 至 3 分别表示视听言动 · X 各项所涉对象或举动 · N 非礼 · F 应禁 · D 实行 · K 克己复礼 · R 为仁

R04-014　一致　四项均逐对象排除非礼的实行，再由这一整体条件得克己复礼及仁，结论保留通则与仁两项。

R10-103　一致　对视听言动各项，由非礼应禁且应禁不做，推出所行均无非礼。再经克己复礼得仁，结论保留所行合礼与仁两项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (N F D : Fin 4 ⟶ X ⟶ Prop) (K R : Prop), (∀ m x, N(m,x) ⟶ F(m,x)) ⟶ (∀ m x, F(m,x) ⟶ ¬ D(m,x)) ⟶ ((∀ m x, D(m,x) ⟶ ¬ N(m,x)) ∧ (((∀ m x, D(m,x) ⟶ ¬ N(m,x)) ⟶ K) ⟶ (K ⟶ R) ⟶ R))
~~~

现行回译　若视听言动中非礼者一概禁做，凡禁做者都不做，则四项中实际所做的都没有非礼。在此之上，若这便足以算克己复礼，又取克己复礼足以为仁，就可推到为仁。

现行符号　Fin 4 依次为视、听、言、动 · X 所涉对象或举动 · N 非礼 · F 禁止 · D 实际做了 · K 克己复礼 · R 为仁

**[LYU-024](../catalog/texts/Analects.md#lyu-024)**

~~~text
∀ (P X : 𝒰) (a : P) (U : P ⟶ X ⟶ Prop) (F D : P ⟶ P ⟶ X ⟶ Prop), (∀ b x, b ≠ a ⟶ U(a,x) ⟶ F(a,b,x)) ⟶ (∀ b x, F(a,b,x) ⟶ ¬ D(a,b,x)) ⟶ (¬ ∃ b x, b ≠ a ∧ U(a,x) ∧ D(a,b,x))
~~~

所读回译　若凡自己不愿受的待遇都不应加给他人，且自己遵行禁令，则不存在自己把不愿承受的待遇施于别人的情形。

题面符号　P 人 · X 待遇 · a 行动者 · U 己不欲受 · F 不应施予 · D 实施

R04-038　一致　他人由 b 异于 a 限定，禁令与实行针对同一待遇 x，遵禁排除了实施这种待遇的见证。

R12-098　一致　不愿受的待遇与实际施予的待遇须同一，受者须异于自己，遵守禁令正好排除这种施予。

现行回译　若凡自己不愿受的待遇都不应加给他人，且自己遵行这项禁令，那么就没有一位他人、一项待遇，使自己把不愿承受的这项待遇加在此人身上。

现行符号　P 人 · X 待遇 · a 行动者 · U 自己不愿受 · F 不应加给他人 · D 已实际施予

**[LYU-025](../catalog/texts/Analects.md#lyu-025)**

~~~text
∀ (N W A L P D : Prop), (¬ N ⟶ ¬ W) ⟶ (¬ W ⟶ ¬ A) ⟶ (¬ A ⟶ ¬ L) ⟶ (¬ L ⟶ ¬ P) ⟶ (¬ P ⟶ D) ⟶ (¬ N ⟶ ¬ W ∧ ¬ A ∧ ¬ L ∧ ¬ P ∧ D)
~~~

所读回译　若名不正致言不顺、言不顺致事不成、事不成致礼乐不兴、礼乐不兴致刑罚不中、刑罚不中致民失措，则名不正时这五项后果一并出现。

题面符号　N 名正 · W 言顺 · A 事成 · L 礼乐兴 · P 刑罚中 · D 民无所措手足

R06-008　一致　从名不正逐项推出言不顺、事不成、礼乐不兴、刑罚不中及民失措，五项在结论中并列。

R08-017　一致　从名不正出发，依次否定言顺、事成、礼乐兴和刑罚中，末项肯定民失措，五项均在结论中。

现行回译　若名不正则言不顺，言不顺则事不成，事不成则礼乐不兴，礼乐不兴则刑罚不中，刑罚不中则民无所措手足，那么名不正时，言不顺、事不成、礼乐不兴、刑罚不中、民无所措手足五项相继成立。

**[LYU-026](../catalog/texts/Analects.md#lyu-026)**

~~~text
∀ (N W A L P D : Prop), (¬ N ⟶ ¬ W) ⟶ (¬ W ⟶ ¬ A) ⟶ (¬ A ⟶ ¬ L) ⟶ (¬ L ⟶ ¬ P) ⟶ (¬ P ⟶ D) ⟶ ((¬ D ⟶ N) ∧ ∃ n w a l p d : Prop, (¬ n ⟶ ¬ w) ∧ (¬ w ⟶ ¬ a) ∧ (¬ a ⟶ ¬ l) ∧ (¬ l ⟶ ¬ p) ∧ (¬ p ⟶ d) ∧ n ∧ d)
~~~

所读回译　在五步前提下，民未失措要求名正。同时另有满足五步条件的情形，名正而民仍失措。

题面符号　N 名正 · W 言顺 · A 事成 · L 礼乐兴 · P 刑罚中 · D 民无所措手足 · 小写字母为反例中同义的量

R02-005　一致　五步导出未失措则名正，另用一组赋值同时满足五步、名正和失措，二者分得清楚。

R11-021　一致　五步推出从民未失措到名正，另用一组命题满足同样五步而名正与失措同真。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (N W A L P D : Prop), (¬ N ⟶ ¬ W) ⟶ (¬ W ⟶ ¬ A) ⟶ (¬ A ⟶ ¬ L) ⟶ (¬ L ⟶ ¬ P) ⟶ (¬ P ⟶ D) ⟶ (¬ D ⟶ P ∧ L ∧ A ∧ W ∧ N)
~~~

现行回译　若名不正则言不顺，言不顺则事不成，事不成则礼乐不兴，礼乐不兴则刑罚不中，刑罚不中则民失措，那么民未失措就须刑罚中、礼乐兴、事成、言顺而名正。

现行符号　N 名正 · W 言顺 · A 事成 · L 礼乐兴 · P 刑罚中 · D 民无所措手足

**[LYU-027](../catalog/texts/Analects.md#lyu-027)**

~~~text
∀ (X : 𝒰) (d z : X) (f : 𝔹 ⟶ X) (g : 𝔹 ⟶ X), (d ≠ z) ⟶ (f(false) = d ∧ f(true) = d) ⟶ (g(false) = z ∧ g(true) = d) ⟶ (f(false) = f(true) ∧ g(false) ≠ g(true) ∧ f(false) ≠ g(false) ∧ f(true) = g(true))
~~~

所读回译　若德与直是不同准则，德读给两种处境都配德，直读给遭怨配直、受德配德，那么两种读法给受德配同一准则，只在报怨一项有别。德读对两种处境所配相同，直读所配有别。

题面符号　X 回应准则 · d 德 · z 直 · false 遭怨 · true 受德 · f 取德读 · g 取直读

R03-064　一致　德读两处取德，直读一处取直一处取德，故读法内部的同异和两读法之间的同异四项俱全。

R12-001　一致　德读两处相同、直读两处相异，横比又恰在遭怨时有别、受德时相同，四项俱全。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (C X : 𝒰) (r b : C) (d z : X) (f g : C ⟶ X), (d ≠ z) ⟶ (f(r) = d ∧ f(b) = d) ⟶ (g(r) = z ∧ g(b) = d) ⟶ (f(r) = f(b) ∧ g(r) ≠ g(b) ∧ f(r) ≠ g(r) ∧ f(b) = g(b))
~~~

现行回译　若德与直指不同准则，读作德便对怨与德都以德报，读作直便以直报怨、以德报德，那么读作德时，报怨与报德遵循同一准则，读作直时，两者各有准则。两种读法彼此相比，报怨的准则不同，报德的准则相同。

现行符号　C 所遇之事 · r 遭怨 · b 受德 · X 回报准则 · d 德 · z 直 · f 读德时所取准则 · g 读直时所取准则

**[LYU-028](../catalog/texts/Analects.md#lyu-028)**

~~~text
∀ (P : 𝒰) (k : P) (K A : P ⟶ Prop), (K(k) ∧ A(k)) ⟶ (¬ ∀ p, K(p) ⟶ ¬ A(p))
~~~

所读回译　若孔子正如晨门所描述，知道目标不能实现而仍去做，则不能说凡知其不可者皆不为。

题面符号　P 人 · k 孔子 · K 知所求不可成 · A 仍为之

R06-009　一致　孔子一身兼有知其不可与仍为之，足以否定所有知其不可者都不为这一全称判断。

R11-032　一致　所知不可成与仍为之同属孔子，故他本人即可反驳凡知不可者皆不为。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (k : P) (C K A : P ⟶ Prop), C(k) ⟶ (∀ p, C(p) ⟶ p = k) ⟶ ((∃ p, C(p) ∧ K(p) ∧ A(p)) ↔ K(k) ∧ A(k))
~~~

现行回译　若子路所说的「孔氏」指 k，且这一次只指 k，那么在他所指的人中，有人既知其不可又仍然去做，恰好等价于这位 k 既知其不可又仍然去做。

现行符号　P 所谈的人 · k 子路所说的孔氏 · C 子路这一声「孔氏」所指 · K 晨门所说的知其不可 · A 晨门所说的仍去做

**[LYU-029](../catalog/texts/Analects.md#lyu-029)**

~~~text
(∃ E B S P : 𝔹 ⟶ Prop, (∀ x, E(x) ⟶ ¬ S(x)) ∧ (∀ x, B(x) ⟶ ¬ P(x)) ∧ E(false) ∧ B(true))
~~~

所读回译　可有两种情形都符合有荐举就非仅凭言、有废言就非仅凭人。一种确有荐举，另一种确有废言。

题面符号　𝔹 两种情形 · E 荐举其人 · B 废弃其言 · S 荐举仅凭言 · P 废言仅凭人

R03-061　一致　两项限制都通用于两种情形，另以不同情形分别见证荐举和废言，并未要求二者互斥。

R10-039　一致　两个限制都通用于两种情形，另指定一处有荐举，另一处有废言，未要求这两种行为互斥。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P W : 𝒰) (said : P ⟶ W ⟶ Prop) (raise : P ⟶ Prop) (discard : W ⟶ Prop) (speechOnly personOnly : P ⟶ W ⟶ Prop), (∀ p w, said(p,w) ⟶ ¬ (raise(p) ∧ speechOnly(p,w))) ⟶ (∀ p w, said(p,w) ⟶ ¬ (discard(w) ∧ personOnly(p,w))) ⟶ (∀ p w, said(p,w) ⟶ (raise(p) ⟶ ¬ speechOnly(p,w)) ∧ (discard(w) ⟶ ¬ personOnly(p,w)))
~~~

现行回译　若君子遵守不单凭一句话举人、不单凭说话的人废言这两项限制，那么对每个人和他说的每一句话，若荐举此人，所凭的便不只这一句。若废弃此言，所凭的便不只是出自此人之口。

现行符号　P 人 · W 言 · said 此人说过这句话 · raise 举其人 · discard 废其言 · speechOnly 荐举只凭这句话 · personOnly 废言只凭是此人说的

**[LYU-030](../catalog/texts/Analects.md#lyu-030)**

~~~text
∀ (P X T : 𝒰) (a : P) (U : T ⟶ P ⟶ X ⟶ Prop) (F D : T ⟶ P ⟶ P ⟶ X ⟶ Prop), (∀ t b x, b ≠ a ⟶ U(t,a,x) ⟶ F(t,a,b,x)) ⟶ (∀ t b x, F(t,a,b,x) ⟶ ¬ D(t,a,b,x)) ⟶ (¬ ∃ t b x, b ≠ a ∧ U(t,a,x) ∧ D(t,a,b,x))
~~~

所读回译　若各次都禁止自己把该次不愿受的待遇施于他人，且每次都遵守，就不存在某次将自己当时不愿受的待遇施于他人的事。

题面符号　P 人 · X 待遇 · T 一生中涉及他人的各次行动 · a 行动者 · U 不愿受 · F 应禁 · D 实施

R03-088　一致　行动者固定，禁令和遵守都针对同一次、同一待遇和同一他人，正可排除所述的实施事例。

R09-033　一致　他人与自己有别，不愿受、禁止、实施都固定同一次行动及同一待遇。遵守禁令便排除此种施加。

现行回译　若每次都禁止自己把当时不愿受的待遇加给他人，又每次都遵行，那么一生中便没有哪一次自己把当时不愿承受的待遇施于他人。

现行符号　P 人 · X 待遇 · T 一生中涉及他人的各次行动 · a 行动者 · U 当时不愿受 · F 当时不应施予 · D 当时实际施予

**[LYU-031](../catalog/texts/Analects.md#lyu-031)**

~~~text
(∃ D T K B : 𝔹 ⟶ Prop, (∀ x, D(x) ∨ T(x) ∨ K(x) ⟶ B(x)) ∧ ∃ x, D(x) ∧ ¬ T(x) ∧ ¬ K(x) ∧ B(x))
~~~

所读回译　可以满足凡有直、谅、多闻之一的交往都受益，并同时有一段交往只具直而仍受益。

题面符号　𝔹 两段交往 · D 友直 · T 友谅 · K 友多闻 · B 受益

R06-015　一致　受益的充分条件是三者至少居一，另有同一段交往直而不谅、不多闻且受益。

R07-082　一致　通则的前件是三项的析取，特例同时具直、无谅、无多闻且受益，恰好只满足其中一项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (D T K P S N B H : X ⟶ Prop), ((∀ x, D(x) ∨ T(x) ∨ K(x) ⟶ B(x)) ∧ (∀ x, P(x) ∨ S(x) ∨ N(x) ⟶ H(x))) ↔ (((∀ x, D(x) ⟶ B(x)) ∧ (∀ x, T(x) ⟶ B(x)) ∧ (∀ x, K(x) ⟶ B(x))) ∧ ((∀ x, P(x) ⟶ H(x)) ∧ (∀ x, S(x) ⟶ H(x)) ∧ (∀ x, N(x) ⟶ H(x))))
~~~

现行回译　与直、谅、多闻中任何一类人结交有益，与便辟、善柔、便佞中任何一类人结交有损。合说这两句，等于分说友直有益、友谅有益、友多闻有益，友便辟有损、友善柔有损、友便佞有损。

现行符号　X 所论的交游 · D 友直 · T 友谅 · K 友多闻 · P 友便辟 · S 友善柔 · N 友便佞 · B 有益 · H 有损

**[LYU-032](../catalog/texts/Analects.md#lyu-032)**

~~~text
∀ (P L S T : Prop), (¬ P ⟶ ¬ S) ⟶ (¬ L ⟶ ¬ T) ⟶ ((S ⟶ P) ∧ (T ⟶ L) ∧ (S ∧ T ⟶ P ∧ L))
~~~

所读回译　若不学诗便无以言、不学礼便无以立，则有以言须学诗，有以立须学礼，兼能言、立须诗礼俱学。

题面符号　P 学诗 · L 学礼 · S 有以言 · T 有以立

R03-048　一致　言、立分别以学诗、学礼为必要条件，两者兼有又推出诗礼俱学，三个合取项齐全。

R10-016　一致　两条未学的后果分别给出能言、能立的必要条件，末项还明确要求兼能者同时学诗学礼。

现行回译　若不学《诗》便无以言，不学礼便无以立，则有以言须学《诗》，有以立须学礼，两者都有所凭便须兼学诗礼。

现行符号　P 学《诗》 · L 学礼 · S 有以言 · T 有以立

**[LYU-033](../catalog/texts/Analects.md#lyu-033)**

~~~text
(∃ n h : 𝔹 ⟶ ℕ, n(false) < n(true) ∧ n(true) ≤ n(false) + 1 ∧ h(false) + 3 ≤ h(true))
~~~

所读回译　可取两人的性与习的位置，使性的位置互异但至多相差一格，习的位置至少相差三格。

题面符号　𝔹 两人 · n 性的示意位置 · h 习的示意位置 · false、true 只用于区分人

R01-078　有差异　公式让性的较高者也在习上较高。中文只给两种差距，容许两人的高低顺序相反。

R07-104　有差异　公式要求同一人的性和习的位置都较高。中文只规定两种距离，性在前而习在后也符合中文，却不符合公式。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P N H : 𝒰) (n : P ⟶ N) (h : P ⟶ H) (near : N ⟶ N ⟶ Prop) (far : H ⟶ H ⟶ Prop) (a b : P), near(n(a),n(b)) ⟶ far(h(a),h(b)) ⟶ (∀ x, ¬ far(x,x)) ⟶ (near(n(a),n(b)) ∧ h(a) ≠ h(b))
~~~

现行回译　若两人就性相近，就习相远，同一项习又不至于与自身相远，那么这两人就性相近，而各自的习确有不同。

现行符号　P 人 · a、b 所比的两人 · N 性的表现 · H 习的表现 · n 各人的性 · h 各人的习 · near 就性说的近 · far 就习说的远

**[LYU-034](../catalog/texts/Analects.md#lyu-034)**

~~~text
∀ (V B : Fin 6 ⟶ Prop) (H : Prop), (((∀ i, V(i) ∧ ¬ H ⟶ B(i)) ↔ (¬ H ⟶ ∀ i, V(i) ⟶ B(i))) ∧ ((∀ i, V(i) ∧ ¬ H ⟶ B(i)) ⟶ (∃ i, V(i) ∧ ¬ B(i)) ⟶ H))
~~~

所读回译　六个条件合说，恰等于不好学时所好的每一项都有各自的偏蔽。在这六个条件下，若有一项所好不见相应之蔽，则好学。

题面符号　Fin 6 依次列仁、知、信、直、勇、刚 · V 好该项 · H 好学 · B 相应之蔽依次为愚、荡、贼、绞、乱、狂

R01-081　一致　第一项把六条条件共用的“不好学”提到全称量词外，第二项以同一项既受喜好又无对应偏蔽推出好学。

R09-059　一致　不好学是六项共用的条件，可以提出全称量词之外。任一项所好而无对应之蔽，在六条件下便推出好学。

现行回译　好仁、知、信、直、勇、刚而不好学，分别有六种偏蔽。总起来说，若不好学，六项中每有所好，便有相应的偏蔽。分说与总说可以互推。在这些条件下，只要有一项确有所好又确无相应的偏蔽，便可推出好学。

现行符号　Fin 6 依次记仁、知、信、直、勇、刚 · V 好此项 · H 好学 · B 六项相应之蔽，依次为愚、荡、贼、绞、乱、狂

**[LYU-035](../catalog/texts/Analects.md#lyu-035)**

~~~text
∀ (P : 𝒰) (w j b : P) (R : P ⟶ Prop) (f : P ⟶ ℕ), (R(w) ∧ R(j) ∧ R(b)) ⟶ (f(w) = 0 ∧ f(j) = 1 ∧ f(b) = 2) ⟶ ((∃ x, R(x) ∧ f(x) = 0) ∧ (∃ x, R(x) ∧ f(x) = 1) ∧ (∃ x, R(x) ∧ f(x) = 2) ∧ ¬ ∃ k, ∀ x, R(x) ⟶ f(x) = k)
~~~

所读回译　若三人皆仁，而三人的主事件分别为离去、为奴、谏死，则仁者中有这三类事例，且不存在一种所有仁者共同的主事件编码。

题面符号　P 人 · w 微子 · j 箕子 · b 比干 · R 仁 · f 所述遭际，0 去、1 为奴、2 谏死

R05-092　一致　三位仁者各自见证一个不同的遭际编码，故三类都有实例，同时排除全体仁者共用单一编码。

R12-003　一致　三名仁者分别见证离去、为奴、谏死三个事件码，三例并存也就排除了所有仁者同用一码。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (w j b : P) (R L S D : P ⟶ Prop), (w ≠ j ∧ w ≠ b ∧ j ≠ b) ⟶ (L(w) ∧ S(j) ∧ D(b)) ⟶ (R(w) ∧ R(j) ∧ R(b)) ⟶ (∃ x y z, (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ (R(x) ∧ L(x)) ∧ (R(y) ∧ S(y)) ∧ (R(z) ∧ D(z)))
~~~

现行回译　若三人各是不同的人，微子离去、箕子为奴、比干谏死，孔子又都许其仁，则有三位彼此不同的仁者，其中一人离去，一人为奴，一人谏而死。

现行符号　P 人 · w 微子 · j 箕子 · b 比干 · R 孔子许其仁 · L 去 · S 为奴 · D 谏而死

**[LYU-036](../catalog/texts/Analects.md#lyu-036)**

~~~text
∀ (P : 𝒰) (p : P) (K S Y : P ⟶ Prop), (K(p)) ⟶ (S(p)) ⟶ (S(p) ⟶ Y(p)) ⟶ (Y(p) ∧ ¬ ∀ x, K(x) ⟶ ¬ S(x))
~~~

所读回译　若一位君子明知“道”不会通行而仍出仕，且其出仕为了行义，则他出仕有行义的目的，可见知道“道”行不通的人也有出仕的。

题面符号　P 人 · p 所论君子 · K 已知“道”不会通行 · S 出仕 · Y 借出仕行义

R01-020　一致　对同一君子由出仕和出仕即行义的条件得到 Y，他也见证了并非凡知其不可行者都不出仕。

R10-108　一致　出仕事实和出仕则行义的条件合起来给出行义目的。此人明知“道”不行仍然出仕，足以反驳凡知者都不仕。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (L D I S Y K : Prop), L ⟶ (L ⟶ D) ⟶ (¬ S ⟶ ¬ I) ⟶ (S ⟶ Y) ⟶ K ⟶ (D ∧ K ∧ (I ⟶ S ∧ Y))
~~~

现行回译　若长幼之节不可废，并依子路之意由此推及君臣之义，又取不仕便不能尽君臣之义、君子出仕为的是行义，且已知此时道不能通行于世，那么虽已知「道之不行」，君臣之义仍不可废。君子若尽这层义，便须出仕，出仕又以行义为旨。

现行符号　L 长幼之节不可废 · D 君臣之义不可废 · I 尽君臣之义 · S 君子出仕 · Y 出仕为行义 · K 已知「道之不行」

**[LYU-037](../catalog/texts/Analects.md#lyu-037)**

~~~text
∀ (D M X : 𝒰) (G : D ⟶ X ⟶ Prop) (C R : M ⟶ X ⟶ Prop) (L : Prop), ((∀ d, ∃ x, G(d,x)) ⟶ (∀ m x, C(m,x) ⟶ R(m,x)) ⟶ L) ⟶ (∀ d, ∃ x, G(d,x)) ⟶ (¬ ∃ m x, C(m,x) ∧ ¬ R(m,x)) ⟶ (L)
~~~

所读回译　若逐日有新知且逐月保有所能足以称为好学，那么逐日均有新知、又确实没有任何一月遗忘了某项所能，就可称为好学。

题面符号　D 日 · M 月 · X 本领或知识 · G 该日新知 · C 该月已有之能 · R 该月仍记得 · L 可称好学

R05-063　一致　每日各有一项新知，逐月保有则改写为找不到一月一项已有而遗忘的本领，仍推出好学。

R12-096　一致　逐日各有新知容许内容随日而变，无一月有已能却遗忘之项正好补足逐月保有条件。

现行回译　若逐日有新知、逐月记住所能就可称好学，而每天确有新知，又没有哪一个月曾把原已掌握的某件事忘了，那么就可以称为好学。

现行符号　D 日 · M 月 · X 所学的事 · G 这天新知 · C 这个月回看时原已掌握 · R 回看时仍记得 · L 可称好学

**[LYU-038](../catalog/texts/Analects.md#lyu-038)**

~~~text
(∃ P S H B : Prop, (¬ P ⟶ H) ∧ (¬ S ⟶ B) ∧ P ∧ ¬ S ∧ B ∧ ¬ H)
~~~

所读回译　存在符合两条未信后果的情形，民已信而所谏者未信，所谏者以为谤己，民却未以为厉己。

题面符号　P 取信于民 · S 取信于所谏者 · H 民以为厉己 · B 所谏者以为谤己

R03-072　一致　同一组取值中，民信且未以为厉己，所谏者未信且以为谤己，两条未信则生相应看法的条件都成立。

R10-076　一致　两条关于未取信后果的条件都成立。民已信且未以为厉己，所谏者未信且以为谤己，四项落在同一情形中。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (recipient : Fin 2 ⟶ P) (trust : P ⟶ Fin 2 ⟶ Prop) (O A : Fin 2 ⟶ Prop) (J : P ⟶ Fin 2 ⟶ Prop), (∀ i, O(i) ⟶ trust(recipient(i),i)) ⟶ (∀ i, A(i) ⟶ ¬ trust(recipient(i),i) ⟶ J(recipient(i),i)) ⟶ (∀ i, A(i) ⟶ ¬ trust(recipient(i),i) ⟶ ¬ O(i) ∧ J(recipient(i),i))
~~~

现行回译　若做到信而后行须先取信于相应的承受者，已有行动却未先取信又会使对方有相应的看法，那么未信便劳民，既未遵守先后之序，百姓又以为是在苦自己。未信便进谏，也未遵守先后之序，听谏者又以为是在谤自己。

现行符号　Fin 2 依次为劳民、进谏 · P 承受者 · recipient 各次的百姓、听谏者 · trust 行事前已取信于这次的承受者 · O 做到信而后行 · A 已经行事 · J 对方分别以为厉己、谤己

**[LYU-039](../catalog/texts/Analects.md#lyu-039)**

~~~text
∀ (X : 𝒰) (T K C : X ⟶ Prop) (F : Prop), (∀ x, ¬ T(x) ∧ K(x) ⟶ C(x)) ⟶ (F ⟶ ∀ x, ¬ C(x)) ⟶ (F ⟶ ∀ x, K(x) ⟶ T(x))
~~~

所读回译　若不教而杀即属虐，且屏四恶要求事事无虐，那么做到屏四恶，就必须在每一次施以死刑前先有教导。

题面符号　X 施政事例 · T 事先已教 · K 杀 · C 虐 · F 屏四恶

R06-017　一致　屏四恶要求每例施政都无虐，结合不教而杀即虐，可知每一次施以死刑前都须有教导。

R09-036　一致　屏四恶推出每一施政事例无虐。不教而杀即虐，因而每个实际施杀的事例都要求事先已教。

现行回译　若不教而杀归为虐，屏四恶又要求在每件事上排除虐，则凡已做到屏四恶，遇有行杀就须先有教导。

**[LYU-040](../catalog/texts/Analects.md#lyu-040)**

~~~text
∀ (M J R T W K L : Prop), (¬ M ⟶ ¬ J) ⟶ (¬ R ⟶ ¬ T) ⟶ (¬ W ⟶ ¬ K) ⟶ (¬ L ⟶ ¬ T) ⟶ ((J ⟶ M) ∧ (T ⟶ L ∧ R) ∧ (K ⟶ W))
~~~

所读回译　若不知命无以为君子、不知礼无以立、不知言无以知人，且不学礼无以立，则有以为君子须知命，有以立须兼学礼与知礼，有以知人须知言。

题面符号　M 知命 · J 有以为君子 · R 知礼 · T 有以立 · W 知言 · K 有以知人 · L 学礼

R02-021　一致　四条否定式条件分别支持三项必要条件，其中有以立同时要求学礼与知礼。

R12-091　一致　四个否定前件逆推三组必要条件，其中能立须同时学礼、知礼，两者没有混同。

现行回译　若不知命便无以为君子，不知礼便无以立，不知言便无以知人，又依伯鱼所述不学礼便无以立，则有以为君子须知命，有以立须学礼而且知礼，有以知人须知言。

**[SMR-001](../catalog/texts/SongMing.md#smr-001)**

~~~text
∀ (T : 𝒰) (R : T → T → Prop) (M S Y : T → Prop), (∀ t, M(t) ⟶ ∃ u, R(t,u) ∧ S(u) ∧ Y(u)) ⟶ (∀ u, S(u) ⟶ ∃ v, R(u,v) ∧ M(v)) ⟶ ∀ t, M(t) ⟶ ∃ u v, R(t,u) ∧ S(u) ∧ Y(u) ∧ R(u,v) ∧ M(v)
~~~

所读回译　若每一动极之后可达一个生阴的静极，每一静极之后可达动极，那么从任一动极出发，能找到这样的静极和随后一个动极。

题面符号　T 阶段 · R 到下一极点 · M 动极 · S 静极 · Y 该静段生阴

R04-037　一致　从每个动极得到的静极 u 同时生阴，第二步仍由这个 u 通往动极 v，两个见证前后相接。

R07-037　一致　第一步找到的生阴静极 u 同时是第二步的起点，下一动极 v 由这同一个 u 到达。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (M S Y E D : ℕ → Prop), (∀ t, M(t) ⟶ ∃ s, t < s ∧ S(s)) ⟶ (∀ s, S(s) ⟶ Y(s)) ⟶ (∀ s, S(s) ⟶ ∃ u, s ≤ u ∧ E(u)) ⟶ (∀ u, E(u) ⟶ ∃ v, u < v ∧ D(v)) ⟶ ∀ t, M(t) ⟶ ∃ s u v, t < s ∧ S(s) ∧ Y(s) ∧ s ≤ u ∧ E(u) ∧ u < v ∧ D(v)
~~~

现行回译　若动到极处便转静，静而生阴，静又能行至其极，静极之后复动，那么从任一动极出发，就能按先后指出生阴的那段静、静极和再一次动。

现行符号　ℕ 阶段序号 · M 动极 · S 转入静段 · Y 这段静生阴 · E 静极 · D 动又起

**[SMR-002](../catalog/texts/SongMing.md#smr-002)**

~~~text
∃ M S : 𝔹 → Prop, M(false) ∧ (∀ i, M(i) ⟶ S(!i)) ∧ (∀ i, S(i) ⟶ M(!i)) ∧ ¬ (∃ i, M(i) ∧ S(i))
~~~

所读回译　存在一组动静谓词，动相确实出现，动转为静，静转为动，且没有一相同时是动和静。

题面符号　i 布尔值标记的两相 · M 动 · S 静 · !i 另一相

R03-085　一致　以标作 false 的一相见证动，两条转化都指向另一相，最后明确排除同相兼有动静。

R12-056　一致　可取假标记动相，换到另一相须静，静又换回动，且两相均排除动静并有。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (m s : X) (R : X → X → Prop), m ≠ s ⟶ R(m,s) ⟶ R(s,m) ⟶ ∀ x, x = m ∨ x = s ⟶ ∃ y, (y = m ∨ y = s) ∧ x ≠ y ∧ R(x,y) ∧ R(y,x)
~~~

现行回译　若分动静为两端，动以静为根，静以动为根，则无论指其中哪一端，都有相异的另一端，两端彼此为根。

现行符号　X 所论诸项 · m 动 · s 静 · R(x,y) x 以 y 为根

**[SMR-003](../catalog/texts/SongMing.md#smr-003)**

~~~text
∀ V M T : Prop, (V ⟶ M) ⟶ (M ⟶ T) ⟶ V ⟶ M ∧ T
~~~

所读回译　静虚能致明，明能致通。在这两项条件下，静虚兼得明、通。

题面符号　V 静虚 · M 明 · T 通

R05-026　一致　静虚推出明，明再推出通，结论把中间所得的明与最后的通一并保留。

R11-047　一致　以静虚致明、明致通为两项前提，给静虚后结论同时保留明与通。

现行回译　若静虚则明，明则通，学者静时能虚，便能明而通。

**[SMR-004](../catalog/texts/SongMing.md#smr-004)**

~~~text
∀ D G P : Prop, (D ⟶ G) ⟶ (G ⟶ P) ⟶ D ⟶ G ∧ P
~~~

所读回译　由动直得公，由公得溥。因此动直时公、溥兼具。

题面符号　D 动直 · G 公 · P 溥

R02-060　一致　动直引出公，公再引出溥，结论以动直为条件并保留公与溥两项。

R08-045　一致　公既由动直推出，又是通往溥的中间项，结论同时保留公和溥。

现行回译　若动直则公，公则溥，学者动时能直，便能公而溥。

**[SMR-005](../catalog/texts/SongMing.md#smr-005)**

~~~text
∀ W V D M T G P : Prop, (W ⟶ V ∧ D) ⟶ (V ⟶ M) ⟶ (M ⟶ T) ⟶ (D ⟶ G) ⟶ (G ⟶ P) ⟶ W ⟶ (M ∧ T) ∧ (G ∧ P)
~~~

所读回译　若无欲使人静虚而动直，且两条进路各自成立，那么无欲者兼具明通和公溥。

题面符号　W 无欲 · V 静虚 · D 动直 · M 明 · T 通 · G 公 · P 溥

R04-074　一致　无欲同时给出静虚和动直，两路分别由静虚经明至通、由动直经公至溥，结论保留四项。

R07-100　存疑　中文只说两条进路各自成立，符号表只列词义，无法核定所指是否逐条包含静虚至明至通、动直至公至溥。

现行回译　若无欲则静虚、动直，且静虚能致明，明则通，动直能致公，公则溥，那么无欲者能兼有明与通、公与溥。

**[SMR-006](../catalog/texts/SongMing.md#smr-006)**

~~~text
∃ F N S : Prop, F ∧ (F ⟶ N) ∧ N ∧ ¬ S
~~~

所读回译　存在四项俱备且由此足以近圣、却还未成圣的赋值。

题面符号　F 兼具四项 · N 近圣 · S 已成圣

R05-058　一致　四项俱备和由此足以近圣共同落实了近圣，赋值还明确否定已成圣，四个合取项都具备。

R09-020　一致　同一赋值中既有四项俱备也有四项足以近圣，实际近圣便随之成立，另有未成圣这一项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ W V D M T G P N : Prop, (W ⟶ V ∧ D) ⟶ (V ⟶ M) ⟶ (M ⟶ T) ⟶ (D ⟶ G) ⟶ (G ⟶ P) ⟶ ((M ∧ T) ∧ (G ∧ P) ⟶ N) ⟶ W ⟶ N
~~~

现行回译　依上条，无欲者静虚而能明通，动直而能公溥。若具此四者可称近圣，那么以无欲为要，便有望近圣。

现行符号　W 无欲 · V 静虚 · D 动直 · M 明 · T 通 · G 公 · P 溥 · N 庶几近圣

**[SMR-007](../catalog/texts/SongMing.md#smr-007)**

~~~text
∀ A B : Prop, Decidable(A) ⟶ (A ⟶ B) ⟶ ¬ (¬ A ∧ B) ⟶ (A ↔ B)
~~~

所读回译　有判定 A 的方法时，若 A 足以得 B，且不可能既非 A 又 B，则 A 与 B 等价。

题面符号　A 能公于己 · B 能公于人 · Decidable 对 A 有肯定或否定的判定

R01-083　一致　判定的是 A，排除的是非 A 与 B 同时成立，配合 A 推 B，所得确为双向等价。

R08-089　一致　A 可判定且 A 推 B，排除非 A 与 B 同真又给出从 B 回到 A 的方向，故得双条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (A B C : X → Prop), (∀ x, A(x) ⟶ B(x)) ⟶ ¬ (∃ x, ¬ A(x) ∧ C(x)) ⟶ ∀ x, (A(x) ⟶ B(x)) ∧ (C(x) ⟶ ¬ ¬ A(x))
~~~

现行回译　依前后两句，凡公于己的，也公于人。既然未有不公于己而能公于人者，那么对任何一位能公于人的，都可排除他不公于己。

现行符号　X 人 · A 公于己 · B 公于人 · C 能公于人

**[SMR-008](../catalog/texts/SongMing.md#smr-008)**

~~~text
∀ (Q : 𝒰) (G H E : Prop) (A : Q → Prop) (r p : Q), (G ⟶ H) ⟶ (H ⟶ E) ⟶ (E ⟶ ∀ q, A(q)) ⟶ G ⟶ A(r) ∧ A(p)
~~~

所读回译　若见大使心泰，心泰使无不足，而无不足能安处所论各境，则见大者在指定的两种境遇下均能安处。

题面符号　G 见其大 · H 心泰 · E 无不足 · Q 境遇 · A 安处 · r、p 两种境遇

R02-090　一致　由见大经心泰到无不足，再将适用于各境的安处分取到 r、p 两处，得到合取。

R07-030　一致　由见大经心泰达到无不足，再将安处各境的全称结论分别用于所指定的两境。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ G H E O C : Prop, (G ⟶ H) ⟶ (H ⟶ E) ⟶ (E ⟶ O) ⟶ (O ⟶ C) ⟶ G ⟶ H ∧ E ∧ O ∧ C
~~~

现行回译　若由见大而心泰，由心泰而无不足，由无不足而处之一，再由处之一而能化齐，那么见其大者，心泰而无不足，在富贵贫贱中处之如一，也就能化而齐。

现行符号　G 见其大 · H 心泰 · E 无不足 · O 富贵贫贱处之一 · C 能化而齐

**[SMR-009](../catalog/texts/SongMing.md#smr-009)**

~~~text
∀ (W T : 𝒰) (L : W → Prop) (R : W → T → T → Prop) (Q F V : W → T → Prop), (∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u, R(w,t,u) ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v, R(w,u,v) ∧ V(w,v)) ⟶ ∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u v, R(w,t,u) ∧ F(w,u) ∧ R(w,u,v) ∧ V(w,v)
~~~

所读回译　若每一合规律历程中有气就会在以后成物，成物又会在以后散为太虚，则每一这样的历程在有气之后都有依次成物、复散的阶段。

题面符号　W 历程 · T 阶段 · L 合乎此理 · R 在该历程中早于 · Q 气 · F 成物 · V 散为太虚

R06-051　一致　每一许可历程从有气的 t 经成物的 u 到复散的 v，前后两段次序由同一个 u 接起来。

R10-005　一致　同一历程中从任一有气时刻 t 取后来的成物时刻 u，再从这个 u 取散为太虚的 v，保留了两次先后关系。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (W : 𝒰) (L : W → Prop) (Q F V : W → ℕ → Prop), (∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u, t < u ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v, u < v ∧ V(w,v)) ⟶ ∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u v, t < u ∧ F(w,u) ∧ u < v ∧ V(w,v)
~~~

现行回译　若在所有合乎此理的历程中，有气之后必有聚而成物之时，成物之后必有复散之时，则在任一这样的历程中，从有气处都能依次找到成物、复散的阶段。

现行符号　W 历程 · ℕ 阶段序号 · L 合乎此理 · Q 有气 · F 聚为物 · V 散为太虚

**[SMR-010](../catalog/texts/SongMing.md#smr-010)**

~~~text
∀ (W T : 𝒰) (L : W → Prop) (R : W → T → T → Prop) (Q F V H : W → T → Prop), (∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u, R(w,t,u) ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v, R(w,u,v) ∧ V(w,v)) ⟶ (∀ w, L(w) ⟶ ∀ v, V(w,v) ⟶ Q(w,v)) ⟶ (∀ w v, V(w,v) ⟶ ¬ H(w,v)) ⟶ ∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ v, Q(w,v) ∧ ¬ H(w,v)
~~~

所读回译　沿用每一许可历程的聚散条件。若太虚必有气，且复散时无形，则任一许可历程只要有气，便有一阶段有气而无形。

题面符号　W、T、L、R、Q、F、V 同 SMR-009 · H 有形

R06-007　一致　聚而成物、复散为太虚沿用同一历程，结论只要求有气与无形同在一个阶段。

R11-085　存疑　后两条与结论吻合，但「聚散条件」指向未附的 SMR-009，无法确认是否包括两次按 R 寻找后续阶段的全称要求。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (W : 𝒰) (L : W → Prop) (Q F V H : W → ℕ → Prop), (∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u, t < u ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v, u < v ∧ V(w,v)) ⟶ (∀ w, L(w) ⟶ ∀ v, V(w,v) ⟶ Q(w,v)) ⟶ (∀ w, L(w) ⟶ ∀ v, V(w,v) ⟶ ¬ H(w,v)) ⟶ ∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u v, t < u ∧ F(w,u) ∧ u < v ∧ V(w,v) ∧ Q(w,v) ∧ ¬ H(w,v)
~~~

现行回译　在合乎此理的历程中，若有气而后聚为物、成物而后复散为太虚，且复散时气仍在而无形，那么从有气处便能指出后来的成物、复散两段，并在后一段指出有气而无形。

现行符号　W 历程 · ℕ 阶段序号 · L 合乎此理 · Q 有气 · F 聚为物 · V 散为太虚 · H 有形

**[SMR-011](../catalog/texts/SongMing.md#smr-011)**

~~~text
∃ H Q : 𝔹 → Prop, H(false) ∧ ¬ H(true) ∧ (∀ i, Q(i)) ∧ ¬ (∀ i, ¬ H(i) ⟶ ¬ Q(i))
~~~

所读回译　有一组赋值使凝时有形，释时此形消失，而两时载体都在，因而从此形不在推不出载体不在。

题面符号　false 凝 · true 释 · H 冰形尚在 · Q 载体尚在

R02-088　一致　释时形已失而载体尚在，连同凝时两者俱在的记录，恰好反驳形失必致载体失。

R07-098　一致　凝时冰形在，释时冰形失而载体仍在，后一个时点反驳了形不在便无载体的通则。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (T : 𝒰) (V G L H Q : T → Prop), (∀ t, V(t) ⟶ ¬ G(t)) ⟶ (∀ t, ¬ G(t) ⟶ ¬ L(t) ∧ ¬ H(t)) ⟶ (∀ t, V(t) ⟶ Q(t)) ⟶ ∀ t, V(t) ⟶ (¬ L(t) ∧ ¬ H(t)) ∧ Q(t)
~~~

现行回译　若气散入太虚时不聚，不聚则离明不得施而无形，又知道太虚不能无气，那么在气散时，离明无所施，形不可见，气仍在。

现行符号　T 所察的情形 · V 气散入太虚 · G 气聚 · L 离明得施 · H 有形 · Q 气在

**[SMR-012](../catalog/texts/SongMing.md#smr-012)**

~~~text
∀ B V Q D : Prop, (B ⟶ V ∧ Q) ⟶ (V ⟶ Q ⟶ D) ⟶ ¬ D ⟶ ¬ B
~~~

所读回译　若该生法带来虚无穷和气有限，两者合起来会使体用隔绝，又不容许这种隔绝，则该生法不能成立。

题面符号　B 张载所批的虚生气说 · V 虚无穷 · Q 气有限 · D 体用殊绝

R03-028　一致　生法同时给出虚无穷和气有限，两项合用才推出体用隔绝，否定隔绝即可否定此生法。

R08-013　一致　虚生气同时带来虚无穷和气有限，二者合致体用殊绝，否定此结果便排除该生法。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ B V Q D : Prop, (B ⟶ V ∧ Q ∧ D) ⟶ ¬ D ⟶ ¬ B
~~~

现行回译　若照张载的理解，虚生气说会带来虚无穷、气有限、体用隔绝，而体用相隔又与通一无二相悖，就应拒绝这种虚生气说。

现行符号　B 所批的虚生气说 · V 虚无穷 · Q 气有限 · D 体用殊绝

**[SMR-013](../catalog/texts/SongMing.md#smr-013)**

~~~text
∃ (B : ℕ → ℕ → Prop) (F : ℕ → Prop), B(2,1) ∧ B(1,0) ∧ ¬ F(0) ∧ ¬ F(1)
~~~

所读回译　可以同时令万物的代表生于有、有生于无，并令无与有都不被判为有限。

题面符号　0 无 · 1 有 · 2 万物的代表 · B(x,y) x 生于 y · F 被判为有限

R04-010　一致　二生于一、一生于零，两条关系可同时成立。零和一都不被判为有限，二是否获此判定未作要求。

R08-020　一致　生于关系的两对依次为万物与有、有与无，有限性只在无和有两项上被否定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (W : X → Prop) (B : X → X → Prop) (a n : X), (∀ x, W(x) ⟶ B(x,a)) ⟶ B(a,n) ⟶ ∀ x, W(x) ⟶ ∃ y, y = a ∧ B(x,y) ∧ B(y,n)
~~~

现行回译　若天下万物都生于有，而有生于无，那么就万物中的每一物，都能指出两句共用的有，此物生于有，有又生于无。

现行符号　X 文中所说各项 · W 属于万物 · B(x,y) x 生于 y · a 有 · n 无

**[SMR-014](../catalog/texts/SongMing.md#smr-014)**

~~~text
∀ (X : 𝒰) (K D U : X → Prop), (∀ x, K(x)) ⟶ (∀ x, D(x) ⟶ U(x)) ⟶ ∀ x, D(x) ⟶ K(x) ∧ U(x)
~~~

所读回译　若凡人皆同胞，且所举诸类皆无告，则这些类别的每一位都是无告的同胞。

题面符号　X 人 · K 同胞 · D 位于所举困境 · U 颠连无告

R03-057　一致　凡人皆同胞给出 K，所举困境者无告给出 U，限定在这些人上便同时有 K 和 U。

R09-093　一致　对同一位处于所举困境的人，全称的同胞断言和该类无告的条件分别给出结论中的两项。

现行回译　若凡人皆同胞，所列诸人又都颠连无告，则这些人中的每一位都是无告的同胞。

**[SMR-015](../catalog/texts/SongMing.md#smr-015)**

~~~text
∀ (X : 𝒰) (K D U H Y : X → Prop), (∀ x, K(x)) ⟶ (∀ x, D(x) ⟶ U(x)) ⟶ (∀ x, K(x) ⟶ U(x) ⟶ H(x) ⟶ Y(x)) ⟶ ∀ x, D(x) ⟶ H(x) ⟶ Y(x)
~~~

所读回译　若众人皆同胞、所列者皆无告，保助无告的同胞体现子职，那么我实际保助所列的某位就有这种意义。

题面符号　K、D、U 同 SMR-014 · H 我确有保助 · Y 此次保助体现子职

R02-066　一致　三条前提中的 K、D、U 分别对应同胞、所列者和无告，实际保助任一所列者即可推出体现子职。

R07-028　一致　众人皆同胞，所列者均无告，保助所列者时三个条件落在同一人身上，因而这次保助体现子职。

现行回译　若凡人皆同胞，所列诸人皆无告，而保助无告的同胞体现子职，那么我若保助其中任何一位，所做的这件事就体现了子职。

现行符号　X 人 · K 同胞 · D 位于所举困境 · U 颠连无告 · H 我确有保助 · Y 此次保助体现子职

**[SMR-016](../catalog/texts/SongMing.md#smr-016)**

~~~text
∀ (X : 𝒰) (L R F J : X → Prop), (∀ x, L(x) ⟶ R(x) ⟶ F(x)) ⟶ (∀ x, F(x) ⟶ J(x)) ⟶ (∃ x, L(x) ∧ R(x)) ⟶ ∃ x, F(x) ∧ J(x)
~~~

所读回译　若对同一事既学又习便熟，熟则心喜，那么有这样一件事就有一件所学已熟且使人喜悦的事。

题面符号　X 所学之事 · L 已学 · R 时习 · F 熟 · J 因该事而喜悦

R06-006　一致　前提要求同一件事既学又习，结论也要求有一件事同时满足熟与因之而喜。

R08-059　一致　学和习落在同一件事上，先得熟，再得喜，末尾存在量词下熟与喜仍属同一事。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (L R F J : X → Prop), (∀ x, L(x) ⟶ R(x) ⟶ F(x)) ⟶ (∀ x, F(x) ⟶ J(x)) ⟶ ∀ x, L(x) ⟶ R(x) ⟶ F(x) ∧ J(x)
~~~

现行回译　若既学而时时习之便熟，熟则心喜，那么凡所学而时时练习的事，学者都能渐渐熟习，心中也因之喜悦。

现行符号　X 所学之事 · L 既学 · R 时时习之 · F 所学熟 · J 由此心中喜悦

**[SMR-017](../catalog/texts/SongMing.md#smr-017)**

~~~text
∃ R I F J : Prop, (R ⟶ I) ∧ (I ⟶ J) ∧ R ∧ J ∧ ¬ F
~~~

所读回译　可使时习足以使所学在我、在我足以使人喜悦，又确有时习和喜悦，同时未设为熟。

题面符号　R 已学而时习 · I 所学在我 · F 熟 · J 说

R04-015　一致　按所设情形读，未设为熟即取 F 为假，时习和喜悦均为真，两步充分条件也都保留。

R07-109　一致　在同一赋值中，时习与喜悦成立，熟取假，时习通向所学在我、再通向喜悦的两条条件都成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ R I J : Prop, (R ⟶ I) ⟶ (I ⟶ J) ⟶ R ⟶ I ∧ J
~~~

现行回译　若时习则所学在我，所学在我故悦，那么学了又时时练习，所学就归自己掌握，心里也因之喜悦。

现行符号　R 既学而时习 · I 所学在我 · J 心中喜悦

**[SMR-018](../catalog/texts/SongMing.md#smr-018)**

~~~text
∀ L S W D : Prop, (L ⟶ ¬ S ⟶ W) ⟶ (S ⟶ ¬ L ⟶ D) ⟶ L ∨ S ⟶ ¬ W ⟶ ¬ D ⟶ ¬ ¬ L ∧ ¬ ¬ S
~~~

所读回译　若学而不思致罔，思而不学致殆，已学或已思至少有一项成立，且两弊俱无，则能逐一排除不学和不思。

题面符号　L 学 · S 思 · W 昏而无得 · D 危而不安

R02-104　一致　至少学或思其一且两弊皆无，分别排除不学与不思，正好对应两个双重否定。

R12-037　一致　学思至少有一且罔殆皆无，结论逐一否定不学和不思，正合两个双重否定的合取。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ L S H P W D : Prop, (L ⟶ ¬ S ⟶ ¬ H) ⟶ (S ⟶ ¬ L ⟶ ¬ P) ⟶ (¬ H ⟶ W) ⟶ (¬ P ⟶ D) ⟶ (L ∧ ¬ S ⟶ W) ∧ (S ∧ ¬ L ⟶ D)
~~~

现行回译　依注，学而不思便未求诸心，思而不学便未习其事。若前一种缺失使人昏而无得，后一种使人危而不安，就分别得到经文所说的罔与殆。

现行符号　L 学 · S 思 · H 求诸心 · P 习其事 · W 昏而无得 · D 危而不安

**[SMR-019](../catalog/texts/SongMing.md#smr-019)**

~~~text
∃ K A : 𝔹 → Prop, K(false) ∧ ¬ K(true) ∧ (∀ x, A(x) ↔ K(x)) ∧ ¬ (∀ x, K(x))
~~~

所读回译　有一事知道，一事不知道，两事的自认都与所知相合，且并非尽知。

题面符号　K 知道该事 · A 自认知道 · false、true 两件事

R02-108　一致　两事有知与无知各一，自认与所知在两事上皆等价，否定尽知也明确保留。

R09-008　一致　两事分别对应知道与不知道，自认逐事与知道双向相合，并非尽知也已单列。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (K A N : X → Prop), (∀ x, A(x) ↔ K(x)) ⟶ (∀ x, N(x) ↔ ¬ K(x)) ⟶ (∃ x, ¬ K(x)) ⟶ (∃ x, N(x) ∧ ¬ A(x)) ∧ ¬ (∃ x, (A(x) ∧ ¬ K(x)) ∨ (N(x) ∧ K(x)))
~~~

现行回译　若所知与所不知都能据实认取，且确有未曾知道的事，那么至少有一件事，自己认作不知，也就没有认作知。凡所认取，既无以不知为知，也无以知为不知。

现行符号　X 所论之事 · K 知道 · A 自认知 · N 自认不知

**[SMR-020](../catalog/texts/SongMing.md#smr-020)**

~~~text
∃ K H : 𝔹 → 𝔹 → Prop, (∀ p, ∃ r, K(p,r)) ∧ (∀ x, ∃ r, H(x,r)) ∧ ∃ p x, ∀ r, H(x,r) ⟶ ¬ K(p,r)
~~~

所读回译　可使每人都知某理、每物都有某理，却有一人面对一物，对此物的每一条理都还不知道。

题面符号　p 学习者 · x 事物 · r 理 · K 知 · H 有该理

R01-039　一致　每人已知某理、每物已有某理，末项先固定一人一物，再对该物的每条理断定此人不知。

R08-107　一致　每人至少知一理，每物至少具一理，末项固定同一人同一物，再对该物所具每一条理否定此人的知。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P X : 𝒰) (K : P → Prop) (H : X → Prop) (O : P → X → Prop), (∀ p, K(p)) ⟶ (∀ x, H(x)) ⟶ (∀ p x, K(p) ⟶ H(x) ⟶ O(p,x)) ⟶ ∀ p x, O(p,x)
~~~

现行回译　若学者之心皆有知，事物皆有理，且依补传的教学要求，心有知便当就有理的事物从已知处再穷究，则每位学者面对各项事物，都当这样用功。

现行符号　P 学者 · X 事物 · K 心有知 · H 物有理 · O 应使学者就此物依已知之理而益穷之

**[SMR-021](../catalog/texts/SongMing.md#smr-021)**

~~~text
∀ (R : 𝒰) (E : R → Prop) (K : Prop), ((∃ r, ¬ E(r)) ⟶ ¬ K) ⟶ K ⟶ ∀ r, ¬ ¬ E(r)
~~~

所读回译　若尚有一理未穷就不能知尽，则知尽时对任一理都不能说它未穷。

题面符号　R 理 · E 已穷 · K 知尽

R05-084　一致　一理未穷就排除知尽，故知尽时须逐理排除未穷，回译用「不能说它未穷」保留双重否定。

R11-084　一致　只要有一理未穷就否定知尽，故给知尽后逐理得到未穷的否定，双重否定范围准确。

现行回译　若尚有一理未穷，知便有未尽之处，那么从知已尽回看，每一理都可以排除尚未穷及的情形。

**[SMR-022](../catalog/texts/SongMing.md#smr-022)**

~~~text
∃ E : ℕ → ℕ → Prop, (∀ n r, E(n,r) ⟶ E(n + 1,r)) ∧ (∀ r, ∃ n, E(n,r)) ∧ (∀ n, ∃ r, ¬ E(n,r))
~~~

所读回译　存在一种进程，已穷的理都能保留，每一理迟早可穷，每一步却都有未穷之理。

题面符号　n 工夫步次 · r 理的编号 · E(n,r) 到该步已穷此理

R03-096　一致　已穷之理下一步仍保留，各理可在不同步次穷尽，各步也可有不同的未穷之理。

R10-008　一致　逐步保留、每一理各有穷尽之时、每一步各有未穷之理三项齐备，后两项的量词次序有别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (T : 𝒰) (L : Prop) (B A M : T → Prop), (L ⟶ ∃ t, B(t)) ⟶ (∀ t, B(t) ⟶ A(t)) ⟶ (∀ t, B(t) ⟶ M(t)) ⟶ L ⟶ ∃ t, B(t) ∧ A(t) ∧ M(t)
~~~

现行回译　若即物穷理用力日久便会豁然贯通，而贯通之时对物无不到，对心无不明，则久用其力，终有一日能贯通，物的表里精粗、心的全体大用同时明白。

现行符号　T 功夫进程中的时机 · L 即物穷理用力已久 · B 豁然贯通 · A 众物表里精粗无不到 · M 吾心全体大用无不明

**[SMR-023](../catalog/texts/SongMing.md#smr-023)**

~~~text
∃ E : ℕ → ℕ → Prop, (∀ n r, E(n,r) ⟶ E(n + 1,r)) ∧ (∀ r, ∃ n, E(n,r)) ∧ ∀ K : ℕ → Prop, (∀ n, (∃ r, ¬ E(n,r)) ⟶ ¬ K(n)) ⟶ ∀ n, ¬ K(n)
~~~

所读回译　存在一种已穷之理得以保留、每一理终能穷及的进程，使任何满足未穷则知不尽的 K 都在每一步不成立。

题面符号　E 同 SMR-022 · K(n) 第 n 步知尽

R04-105　一致　同一进程逐步保留已穷之理，每理各有穷及时刻。凡有一理未穷便排除知尽的 K，都在每步为假。

R11-012　一致　保留已穷之理与每理终能穷及同属一进程，任一符合限制的 K 在该进程每步皆假。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (T : 𝒰) (L : Prop) (B A M G Z : T → Prop), (L ⟶ ∃ t, B(t)) ⟶ (∀ t, B(t) ⟶ A(t)) ⟶ (∀ t, B(t) ⟶ M(t)) ⟶ (∀ t, A(t) ⟶ G(t)) ⟶ (∀ t, M(t) ⟶ Z(t)) ⟶ L ⟶ ∃ t, B(t) ∧ G(t) ∧ Z(t)
~~~

现行回译　承接上条，若所到遍及众物表里精粗即称物格，心的全体大用无不明即称知至，则用力已久，到了豁然贯通之时，便能兼说物格、知至。

现行符号　T 时机 · L 即物穷理用力已久 · B 豁然贯通 · A 众物表里精粗无不到 · M 吾心全体大用无不明 · G 物格 · Z 知至

**[SMR-024](../catalog/texts/SongMing.md#smr-024)**

~~~text
∃ (K E : 𝔹 → Prop) (A : 𝔹 → 𝔹 → Prop), (∀ s, K(s) ⟶ ∃ t, A(s,t) ∧ E(t)) ∧ K(false) ∧ ¬ E(false)
~~~

所读回译　存在知已尽的当下。每个知尽状态都有可达的意实状态，然而当下意尚未实。

题面符号　K 知尽 · A 可由此实践到达 · E 意实 · false 当下 · true 另一状态

R06-105　一致　当下知尽且意未实，通则只要求每个知尽状态可达某个意实状态，故当下与可达的意实状态有别。

R10-107　一致　false 所指的当下既知尽又未意实。每个知尽状态仍各有可达的意实状态，未要求当下已经达到。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (S : 𝒰) (A : S → S → Prop) (K E P : S → Prop), (∀ s, K(s) ⟶ ∃ t, A(s,t) ∧ E(t)) ⟶ (∀ t, E(t) ⟶ ∃ u, A(t,u) ∧ P(u)) ⟶ ∀ s, K(s) ⟶ ∃ t u, A(s,t) ∧ E(t) ∧ A(t,u) ∧ P(u)
~~~

现行回译　若知尽便有使意实的可能，意实便有使心正的可能，则从知尽之处可以说到意实，又可由意实说到心正。

现行符号　S 修习情形 · A(s,t) 从 s 可以做到 t · K 知尽 · E 意实 · P 心正

**[SMR-025](../catalog/texts/SongMing.md#smr-025)**

~~~text
∀ (I : 𝒰) (K D : Prop) (E : I → Prop), (D ↔ K ∧ ∃ i, ¬ E(i)) ⟶ K ⟶ ¬ D ⟶ ¬ (∃ i, ¬ E(i))
~~~

所读回译　若把自欺界定为知当为而有一念未实，则知当为且无自欺时，不可能指出任何一念未实。

题面符号　I 意念 · K 知当为善去恶 · E 此念实 · D 自欺

R03-054　一致　自欺按双向定义须同时知当为且有未实之念，已知当为却无自欺便排除存在这样的念。

R09-023　一致　自欺按知当为与至少一念未实的合取来界定，给定已知又无自欺，所排除的是任何未实之念的存在。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (I : 𝒰) (K D : Prop) (E : I → Prop), (K ∧ (∃ i, ¬ E(i)) ⟶ D) ⟶ K ⟶ ¬ D ⟶ ¬ (∃ i, ¬ E(i))
~~~

现行回译　若知当为善去恶而有一念未实就有自欺，那么在已知当为善去恶、又确能不自欺时，便可排除尚有一念未实。

现行符号　I 所发的意念 · K 知当为善去恶 · E 此念实 · D 自欺

**[SMR-026](../catalog/texts/SongMing.md#smr-026)**

~~~text
∀ (P : 𝒰) (R A : P → Prop), (∃ p, R(p) ∧ ¬ A(p)) ⟶ ¬ (∀ p, R(p) ⟶ A(p))
~~~

所读回译　只要有一位知当孝而从未行孝者，就不能说凡如此知者都已行孝。

题面符号　P 人 · R 知道当孝的规范 · A 截至评断时曾行孝

R02-106　一致　同一位知当孝者截至评断时未行孝，正是对凡知者都已行孝的反例。

R07-017　一致　同一位知当孝者截至评断时未曾行孝，就足以否定知者都曾行孝的全称断言。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (R S F B : P → Prop), (∃ p, R(p) ∧ S(p) ∧ ¬ F(p) ∧ ¬ B(p)) ⟶ ¬ (∀ p, R(p) ⟶ F(p)) ∧ ¬ (∀ p, S(p) ⟶ B(p))
~~~

现行回译　若确有知父当孝、知兄当弟而不能行孝行弟的人，便不能说凡知父当孝者都能行孝，也不能说凡知兄当弟者都能行弟。

现行符号　P 人 · R 知父当孝 · S 知兄当弟 · F 能行孝 · B 能行弟

**[SMR-027](../catalog/texts/SongMing.md#smr-027)**

~~~text
∀ (P : 𝒰) (R A K : P → Prop), (∃ p, R(p) ∧ ¬ A(p)) ⟶ (∀ p, K(p) ⟶ A(p)) ⟶ ∃ p, R(p) ∧ ¬ K(p)
~~~

所读回译　若有人知当孝却未曾行孝，又只在已行孝时才能称知孝，则有人知当孝却不可称知孝。

题面符号　P、R、A 同 SMR-026 · K 按答语可称知孝

R06-061　一致　“只在已行孝时才能称知孝”对应 K 推出 A，因而所举知当孝却未行孝者也不能称知孝。

R08-022　存疑　可核实 K 以 A 为必要条件，且结论保留 R。题面将 R、A 的释义转引至未提供的 SMR-026，无法核准其所指。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (K L F B : P → Prop), (∀ p, K(p) ⟶ F(p)) ⟶ (∀ p, L(p) ⟶ B(p)) ⟶ ∀ p, (¬ F(p) ⟶ ¬ K(p)) ∧ (¬ B(p) ⟶ ¬ L(p))
~~~

现行回译　若可称知孝须本人已行过孝，可称知弟须本人已行过弟，那么本人未曾行孝便不可称知孝，未曾行弟便不可称知弟。

现行符号　P 人 · K 可称知孝 · L 可称知弟 · F 已曾行孝 · B 已曾行弟

**[SMR-028](../catalog/texts/SongMing.md#smr-028)**

~~~text
∀ (P : 𝒰) (R A K : P → Prop), (∃ p, R(p) ∧ ¬ A(p)) ⟶ (∀ p, K(p) ⟶ A(p)) ⟶ ¬ (∀ p, R(p) ⟶ K(p))
~~~

所读回译　给定徐爱的实例及王阳明的称知条件，就不可能再对所有人承认由知当孝即可称知孝。

题面符号　R 知当孝 · A 曾行孝 · K 可称知孝

R05-073　一致　徐爱的实例按知当孝而未行孝理解，称知条件要求称知孝者曾行孝，故该例正好否定由 R 普遍推出 K。

R10-110　存疑　结论是否定由知当孝普遍推出可称知孝。中文仅以人名指代事例和条件，题面未释其是否分别为知而未行及称知必行。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (S F B K L : P → Prop), (∀ p, K(p) ⟶ F(p)) ⟶ (∀ p, L(p) ⟶ B(p)) ⟶ ∀ p, S(p) ∧ ¬ F(p) ∧ ¬ B(p) ⟶ ¬ K(p) ∧ ¬ L(p)
~~~

现行回译　依称知孝、知弟各须已经行过的条件，凡只会说孝弟的话，既未行过孝也未行过弟的，便既不可称知孝，也不可称知弟。

现行符号　P 人 · S 晓得说孝弟的话 · F 已曾行孝 · B 已曾行弟 · K 可称知孝 · L 可称知弟

**[SMR-029](../catalog/texts/SongMing.md#smr-029)**

~~~text
∀ (T : 𝒰) (H D : T → Prop) (R : T → T → Prop), (∀ t, H(t) ⟶ D(t)) ⟶ ¬ (∃ t u, H(t) ∧ ¬ D(t) ∧ R(t,u) ∧ D(u))
~~~

所读回译　若每次闻恶臭时已厌恶，就不存在某次闻时并不厌恶而后来才厌恶的记录。

题面符号　T 时刻 · H 闻恶臭 · D 厌恶 · R 严格在后

R02-076　一致　闻时尚未厌恶和稍后厌恶分属两个时刻，所排除的是同时具备这两段记录的情形。

R08-047　一致　全称条件把闻与厌恶放在同一时刻 t，排除了 t 未厌恶而到后时 u 才厌恶的记录。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (H D : ℕ → Prop), (∀ t, H(t) ⟶ D(t)) ⟶ ¬ (∃ t u, t < u ∧ H(t) ∧ ¬ D(t) ∧ D(u))
~~~

现行回译　若闻到这股恶臭时已经厌恶，就不会有先闻时尚未厌恶、后来才厌恶的情形。

现行符号　ℕ 所记时刻的序号 · H 闻到这股恶臭 · D 厌恶这股气味

**[SMR-030](../catalog/texts/SongMing.md#smr-030)**

~~~text
∃ V H D : 𝔹 → Prop, (∀ t, H(t) ⟶ D(t)) ∧ V(false) ∧ ¬ H(false) ∧ ¬ D(false) ∧ H(true) ∧ ¬ (∀ t, V(t) ⟶ D(t))
~~~

所读回译　有一种模型，凡闻者甚恶，鼻塞时虽见却未闻也未甚恶，另一次确实闻到，因此看见并不保证甚恶。

题面符号　V 看见臭物 · H 闻臭 · D 甚恶 · false 鼻塞 · true 另一次闻到

R05-048　一致　鼻塞时见而未闻也未甚恶，另一次确有闻臭，合乎凡闻即甚恶，同时给出见而不甚恶的实例。

R08-025　一致　鼻塞时见而未闻也未甚恶，另一次确实闻到。前一次已足以否定看见总能保证甚恶。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ N V H D K : Prop, (N ⟶ ¬ H) ⟶ (V ⟶ ¬ H ⟶ ¬ D) ⟶ (¬ H ⟶ ¬ K) ⟶ N ⟶ V ⟶ V ∧ ¬ H ∧ ¬ D ∧ ¬ K
~~~

现行回译　依此例，鼻塞使人闻不到臭味。若见物而未闻便不甚厌恶，未闻便未尝知臭，则鼻塞者虽看得见这件东西，却未闻其臭，既不甚厌恶，也说不上知臭。

现行符号　N 鼻塞 · V 见臭物在前 · H 闻得该臭 · D 甚恶 · K 知臭

**[SMR-031](../catalog/texts/SongMing.md#smr-031)**

~~~text
∃ (P : 𝔹 → Prop) (R : 𝔹 → 𝔹 → Prop), (∀ x y, R(x,y) ⟶ P(y)) ∧ ∃ x y, x ≠ y ∧ R(x,y) ∧ ¬ P(x)
~~~

所读回译　可以有人知悉他人受痛、受痛者也确实痛过，而该知悉者未亲历痛。即便每条知悉都有实痛作根据，也推不出知悉者自己痛过。

题面符号　P 本人有过痛感 · R 知悉另一人的疼痛 · 两个布尔值指两人

R02-017　一致　每条知悉都要求被知者痛过，反例中知悉者与被知者不同且前者没痛过，主客方向无误。

R11-074　一致　每次知悉都保证被知者有痛，另有相异两人且知者无痛的同一见证，明确区分了关系两端。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P X : 𝒰) (a c h : X) (K E : P → X → Prop), (∀ p, K(p,a) ⟶ E(p,a)) ⟶ (∀ p, K(p,c) ⟶ E(p,c)) ⟶ (∀ p, K(p,h) ⟶ E(p,h)) ⟶ ∀ p x, x = a ∨ x = c ∨ x = h ⟶ K(p,x) ⟶ E(p,x)
~~~

现行回译　若知痛须自己痛过，知寒须自己寒过，知饥须自己饥过，那么对所举三种感受中的任一种，说某人知它，便须此人自己经历过它。

现行符号　P 人 · X 所感 · a 痛 · c 寒 · h 饥 · K(p,x) 此人知此感受 · E(p,x) 此人已经亲历此感受

**[SMR-032](../catalog/texts/SongMing.md#smr-032)**

~~~text
∀ (X : 𝒰) (C H S L : X → Prop) (b t s : X), C(b) ∧ ¬ H(b) ⟶ C(t) ∧ ¬ S(t) ⟶ C(s) ∧ ¬ L(s) ⟶ ¬ (∀ x, C(x) ⟶ H(x)) ∧ ¬ (∀ x, C(x) ⟶ S(x)) ∧ ¬ (∀ x, C(x) ⟶ L(x))
~~~

所读回译　若对非同类的鸟兽、无知觉的草木、无生意的瓦石各有相应关切，则同类、知觉、生意没有一项是受到关切的必要条件。

题面符号　X 对象 · C 有相应关切 · H 同类 · S 有知觉 · L 有生意 · b 鸟兽 · t 草木 · s 瓦石

R02-027　一致　三个对象分别显示有相应关切而缺同类、知觉或生意，正好逐一否定三种必要条件。

R11-064　一致　鸟兽、草木、瓦石各自受到关切，却分别缺同类、知觉、生意，恰好分开否定三个必要条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (X : 𝒰) (a b c d : X) (V C : X → Prop), (V(a) ⟶ C(a)) ⟶ (V(b) ⟶ C(b)) ⟶ (V(c) ⟶ C(c)) ⟶ (V(d) ⟶ C(d)) ⟶ ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ⟶ V(x) ⟶ C(x)
~~~

现行回译　若见孺子入井有恻隐，见鸟兽哀鸣觳觫有不忍，见草木摧折有悯恤，见瓦石毁坏有顾惜，则就所举的四种情形，遇到其中任何一种，心都有相应的感发。

现行符号　X 所遇的情形 · a 孺子入井 · b 鸟兽哀鸣觳觫 · c 草木摧折 · d 瓦石毁坏 · V 见到此情形 · C 相应的恻隐、不忍、悯恤或顾惜

**[SMR-033](../catalog/texts/SongMing.md#smr-033)**

~~~text
∃ C : ℕ → Prop, C(0) ∧ C(1) ∧ C(2) ∧ C(3) ∧ ¬ (∀ x, C(x))
~~~

所读回译　存在对前四个对象均有关切，仍有对象不在关切范围内的赋值。

题面符号　0 至 3 分指四例 · C 表示对某对象有相应关切

R02-093　一致　对 0 至 3 的关切同时成立，否定全称关切意味着前四例之外至少有一例缺少关切。

R08-082　一致　关切谓词在编号零至三上都成立，末项否定其普遍成立，留下至少一个未被关切的对象。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P : 𝒰) (S B R M D : P → Prop), (∀ p, S(p) ⟶ B(p)) ⟶ (∀ p, B(p) ⟶ R(p) ∧ M(p)) ⟶ (∀ p, R(p) ⟶ M(p) ⟶ D(p)) ⟶ ∀ p, S(p) ⟶ B(p) ∧ R(p) ∧ M(p) ∧ D(p)
~~~

现行回译　小人之心也有一体之仁。若此仁根于天命之性，自然灵昭不昧，正所以称为明德，那么小人心中本有的这份仁，也因同根于天命之性、同样灵昭不昧而称明德。

现行符号　P 人 · S 小人 · B 本有一体之仁 · R 此仁根于天命之性 · M 自然灵昭不昧 · D 此即明德

**[SMR-034](../catalog/texts/SongMing.md#smr-034)**

~~~text
∀ (P T : 𝒰) (B : P → Prop) (U C : P → T → Prop) (p : P), (∀ q, B(q)) ⟶ (∀ q t, B(q) ⟶ U(q,t) ⟶ C(q,t)) ⟶ (∃ t, U(p,t)) ⟶ ∃ t, C(p,t)
~~~

所读回译　若人人本有此仁，且在相应遇物条件下本有而未蔽即显现，那么此人若有一次未蔽的时机，就有一次仁心显现的时机。

题面符号　P 人 · T 遇物时机 · B 本有一体之仁 · U 未蔽 · C 仁心显现 · p 此人

R02-040　一致　显现规则对所有人和时机成立，给定者有未蔽时机即有显现时机，未加强为时时显现。

R10-066　一致　人人本有此仁，故也包括 p。只要取 p 未蔽的一次时机就满足显现条件，结论也只要求此人有一次显现。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (P T : 𝒰) (S B : P → Prop) (U V C : P → T → Prop), (∀ p, S(p) ⟶ B(p)) ⟶ (∀ p t, B(p) ⟶ U(p,t) ⟶ V(p,t) ⟶ C(p,t)) ⟶ ∀ p t, S(p) ⟶ U(p,t) ⟶ V(p,t) ⟶ B(p) ∧ C(p,t)
~~~

现行回译　若小人也本有一体之仁，此仁在未动于欲、未蔽于私时就能显现，那么小人遇物而未动于欲、未蔽于私时，既本有此仁，也能在此时显出这份仁心。

现行符号　P 人 · T 遇物之时 · S 小人 · B 本有一体之仁 · U 未动于欲 · V 未蔽于私 · C 在此时显出一体之仁

**[SMR-035](../catalog/texts/SongMing.md#smr-035)**

~~~text
∀ (I X : 𝒰) (R : I → X → Prop) (G E : I → Prop) (W : X → Prop) (A : I → X → Prop), (∀ i, ∃ x, R(i,x)) ⟶ (∀ i x, G(i) ⟶ R(i,x) ⟶ ¬ A(i,x) ⟶ ¬ W(x) ∧ ¬ E(i)) ⟶ ∀ i, G(i) ⟶ E(i) ⟶ ∃ x, R(i,x) ∧ ¬ ¬ A(i,x)
~~~

所读回译　每一念都有所指。若知善欲好而在所指之事上未做，会使物未格、意未诚，那么对于已诚的这类意念，就有一件所指的事，不能说在这件事上没有实做。

题面符号　I 意念 · X 事 · R 指向 · G 良知知善且诚欲好之 · E 意已诚 · W 该物已格 · A 在此事上实为此善

R02-102　一致　每一念都有所指，已诚且知善欲好的意念，至少有一件所指之事可排除未实做，正合对 A 的双重否定。

R11-038　一致　每念有所指，知善欲好而未实做会同时否定物格与意诚，故意诚者有一所指之事满足双重否定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (I X : 𝒰) (R W : I → X → Prop), (∀ i, ∃ x, R(i,x)) ⟶ (∀ i x, R(i,x) ⟶ W(i,x)) ⟶ ∀ i, ∃ x, R(i,x) ∧ W(i,x)
~~~

现行回译　若每一念所发都有其事，意所在的事就称为物，那么每一念都能指出它所向的事，这件事正是就此念所说的物。

现行符号　I 所发的意念 · X 事 · R(i,x) 意在此事 · W(i,x) 此事就这一念称物

**[SMR-036](../catalog/texts/SongMing.md#smr-036)**

~~~text
∀ G A W E : Prop, Decidable(A) ⟶ (G ⟶ ¬ A ⟶ ¬ W ∧ ¬ E) ⟶ G ⟶ W ∨ E ⟶ A
~~~

所读回译　若知善欲好而未做会同时留下物未格、意未诚，且确有此善愿，那么物已格或意已诚，其中任一都排除未做。在行动可判定时就推出实做。

题面符号　G 良知知善且诚欲好之 · A 在此事实为 · W 该物已格 · E 此意已诚

R01-055　一致　由善愿和未做推出两项均未成，任一已成便排除未做，借 A 可判定才得到实做。

R09-100　一致　给定善愿，未做会同时否定物格和意诚，任一成立都排除未做。中文也保留了推出实做所需的可判定性。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (I X : 𝒰) (R : I → X → Prop) (G B : I → Prop) (A D : I → X → Prop) (W : X → Prop) (E : I → Prop), (∀ i x, R(i,x) ⟶ G(i) ⟶ ¬ A(i,x) ⟶ ¬ W(x) ∧ ¬ E(i)) ⟶ (∀ i x, R(i,x) ⟶ B(i) ⟶ ¬ D(i,x) ⟶ ¬ W(x) ∧ ¬ E(i)) ⟶ ∀ i x, R(i,x) ⟶ (G(i) ∧ ¬ A(i,x)) ∨ (B(i) ∧ ¬ D(i,x)) ⟶ ¬ W(x) ∧ ¬ E(i)
~~~

现行回译　依这两句，就一念所及的每一事，若知其善、诚欲好之，却未在此实为，或知其恶、诚欲恶之，却未在此实去，则此物尚未格，此意也尚未诚。

现行符号　I 意念 · X 事 · R 意在此事 · G 知其善而诚欲好之 · B 知其恶而诚欲恶之 · A 在此事上实为其善 · D 在此事上实去其恶 · W 此物已格 · E 此意已诚

### 十七章的逐项对读

列出 399 项。在本组全部题目中，回译有 399 项调整，符号释义有 0 项调整。

**[Read.Brandom.asymmetry](systems/parallel/Brandom.md#asymmetry)**

~~~text
∃ a b ea eb : Bool → Prop, (∀ k, ea k → a k) ∧ (∀ k, eb k → b k) ∧ (∃ k, ea k) ∧ (∃ k, eb k) ∧ Bars a eb ∧ (∀ k, ¬ (ea k ∧ eb k)) ∧ ¬ Bars b ea
~~~

所读回译　有两种记分状态，各项资格都连着相应承诺且各有实例。承担 A 时无 B 的资格，两资格从未并存，承担 B 却仍可有 A 的资格。

T05-009　一致　两种资格各有实例且蕴涵相应承诺。A 排除 B 资格，反向却有反例，两资格也不共现。

T12-006　一致　两种资格各有实例且分别要求对应承诺。A 排除 B 的资格，反向排除却失败，两资格仍不能同具。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S : Type} (a b ea eb : S → Prop), Bars a eb → (((∀ s, ea s → a s) → ∀ s, ¬ (ea s ∧ eb s)) ∧ ((∀ s, ¬ (ea s ∧ eb s)) → (Bars b ea ↔ ∀ s, b s → ¬ eb s → ¬ ea s)))
~~~

现行回译　若承担 A 排除对 B 的资格，且只计已承担的 A 的资格，两项资格便不能并存。既知不能并存，要得到承担 B 也排除对 A 的资格，余下恰须说明，已承担 B 却无 B 的资格时，也不能对 A 有资格。

**[Read.Brandom.barns](systems/parallel/Brandom.md#barns)**

~~~text
∀ k : Nat, 0 < k → Enough k 1 0 ∧ ¬ Enough k 1 2 ∧ Enough k (k*2) 2 ∧ ¬ Enough k (k*2) 3 ∧ 1 < k*2
~~~

所读回译　取正整数 k，让真例数至少为假例的 k 倍才算通过。从一真零假，到一真两假，再到2k 真两假、2k 真三假，判定依次通过、不过、通过、不过，并且第三次确有真例增添。

T05-091　一致　正整数 k 下逐次比较真例数与 k 倍假例数，依次通过、失败、通过、失败，且 2k 严格大于一。

T07-005　一致　按真例数不小于假例数乘 k 检验，四次门槛为零、2k、2k、3k，且正整数 k 保证 2k 大于一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (licensed : (X → Prop) → Prop) (county state country : X → Prop) (here : X), county here → Stronger county state → Stronger state country → ¬ licensed county → licensed state → ¬ licensed country → (county here ∧ state here ∧ country here) ∧ ¬ (∀ u v, u here → Stronger u v → licensed v → licensed u) ∧ ¬ (∀ u v, u here → Stronger u v → licensed u → licensed v)
~~~

现行回译　所在地在县内，县属该州，州在该国，三项判断都真。若报告配州的条件能支持结论，配县或配国家的条件都不能，那么把已用的真实附加前提收窄或放宽，都没有一般的保留保证。

**[Read.Brandom.carried](systems/parallel/Brandom.md#carried)**

~~~text
∀ {P C : Type} (G : P → P → Prop) (c : P → Batch C) (x y z : P), Develops G c x y → Develops G c y z → Sub (c x) (c z) ∧ (Develops G c x z ↔ G x z)
~~~

所读回译　若中项承接首项、末项承接中项，末项已含首项的内容。末项算不算直接承接首项，恰好取决于前后两项间是否也有指定的产生关系。

T03-071　一致　两次承接使内容包含关系可传到首末两项。此时承接定义的另一条件恰为首项和末项之间的产生关系。

T07-017　一致　两次承接已经保证内容从首项包含到末项，按承接的合取定义，剩下的条件恰是首末间的产生关系。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (gen : P → P → Prop) (c : P → Batch C), (∀ x y z, gen x y → gen y z → gen x z) → ∀ (x y z : P), gen x y → gen y z → ((Develops gen c x z ↔ Sub (c x) (c z)) ∧ (Develops gen c x y → Develops gen c y z → Develops gen c x z))
~~~

现行回译　若甲产生乙、乙产生丙，依产生的传递性，丙承接甲恰在丙的表达范围包含甲的范围时。若乙已经承接甲，丙又承接乙，首尾也就必有这样的承接。

**[Read.Brandom.collapseBox](systems/parallel/Brandom.md#collapsebox)**

~~~text
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ X p, I (Add X (L p)) ↔ I X ∨ ¬ Forces I NoItems p
~~~

所读回译　在持续性与必然引入条款下，加必然 p 后不融贯，恰在原集已不融贯或空前提推不出 p 时。

T01-088　一致　在持续性和必然引入条款下，加入「必然 p」后不融贯的充要条件是原已不融贯或空前提推不出 p。

T12-055　一致　在持续性与必然引入两个前提下，右侧析取原集不融贯和空集不能推出 p，恰好刻画加入必然 p 后的不融贯。

现行回译　依 LI 和一般持续性，给 X 添入「必然 p」后不融贯，恰在 X 本已不融贯，或者空前提推不出 p 时。

**[Read.Brandom.counsel](systems/parallel/Brandom.md#counsel)**

~~~text
∀ {A : Type} (prosecutor defence trust : A → Prop), (∃ x, prosecutor x ∧ trust x) → (∀ x, defence x → ¬trust x) → About prosecutor trust ∧ ¬ About defence trust ∧ ∃ x, prosecutor x ∧ ¬defence x
~~~

所读回译　若检方称作惯说谎者的一人正被辩方当作可信证人，而辩方所称惯说谎者都不被它信任，改用辩方自己的描述就得不到原归属。

T01-073　一致　检方所指的可信者必不在辩方的说谎者之列，故原归属成立、换用辩方描述后失败，也见证两种描述的差别。

T07-060　一致　检方所指的可信证人必不在辩方所指者中，故他也见证两描述的差别。辩方所指者一概不受信任，原归属随之失效。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (trust : T → Prop) (own attributed : T → T → Prop) (witness liar : T), trust witness → own witness liar → (About trust own liar ∧ (attributed witness liar → About trust attributed liar) ∧ (¬ About trust attributed liar ↔ ∀ t, trust t → ¬ attributed t liar))
~~~

现行回译　依检察官的同一认定，可以说辩方就这个说谎成性的人主张他是可信的证人。若检方也把这个同一式归给辩方，便能照此作从言的转述。要说没有一条这样的从言转述可用，须逐一查看辩方称为可信的各人，确认没有一位能依辩方自己的认定换称为这个说谎成性的人。

**[Read.Brandom.cycle](systems/parallel/Brandom.md#cycle)**

~~~text
∀ {X : Type} (a b c : X), ¬∃ u : X → Nat, u b < u a ∧ u c < u b ∧ u a < u c
~~~

所读回译　固定同一背景，不能用一份自然数效用表同时严格排列甲胜乙、乙胜丙、丙胜甲。

T04-068　一致　三个严格不等式共用同一自然数赋值，按顺序连起来会得甲严格胜过自身，正是中文排除的循环。

T07-066　一致　同一张效用表若实现三项严格偏好，就有乙低于甲、丙低于乙、甲低于丙的循环，与自然数严格序矛盾。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (raw considered : X → X → Prop) (a b c : X), raw a b → raw b c → raw c a → (∀ x y z, considered x y → considered y z → considered x z) → (∀ x y, considered x y → ¬ considered y x) → (considered a b → considered b c → ¬ considered c a) ∧ ¬ (∀ x y, raw x y → considered x y)
~~~

现行回译　设甲胜乙、乙胜丙、丙胜甲都在初步偏好中。若经审思保留的严格偏好可传递且不对称，保留前两项便不能再保留第三项，于是不能原样保留每一项初步偏好。

**[Read.Brandom.definiteCost](systems/parallel/Brandom.md#definitecost)**

~~~text
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → ∀ (g : S → Prop) (a b : S), R g a → ¬R (Add g b) a → ¬ CT R
~~~

所读回译　原推论在添加某项后失效，在包含与条件式双向规则下，就不能再对这套关系无条件使用累积传递。

T03-044　一致　给定包含与双向规则，再有一次添加前提后丢失结论的实例，就能否定累积传递的普遍有效性。

T11-064　一致　在包含和条件式双向规则下，原能推出 a 而加入 b 后推不出 a，正是公式用来否定累积传递的情形。

现行回译　若原来能推出 A，添 B 后却推不出 A，同时保留包含和条件句的双向规则，累积传递就不能通用于这套推论。

**[Read.Brandom.downward](systems/parallel/Brandom.md#downward)**

~~~text
∀ {X : Type} (p : X → Prop) (join : X → X → X), (∀ a b, p (join a b) → p a) ↔ ∀ s : X → Prop, (∀ a, s a → ¬p a) → ∀ a b, s a → ¬p (join a b)
~~~

所读回译　合并后可能就要求原状态可能，等价于任取一批不可能的状态，它们各自再合并任何状态都仍不可能。

T05-016　一致　左式从合并可能推出首项可能，右式对任意不可能状态集要求其中各项再合并仍不可能。

T09-018　一致　由合并后可能回推第一项可能，逆否即第一项不可能时任意合并仍不可能。取单项类即可反推。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S C : Type} (possible : S → Prop) (fuse : S → S → S) (states : C → S → Prop) (append : C → C → C), (∀ c d v, states (append c d) v → ∃ s t, states c s ∧ v = fuse s t) → (∀ s t, ∃ c d, (∀ v, states c v ↔ v = s) ∧ (∀ v, states d v ↔ v = t) ∧ states (append c d) (fuse s t)) → ((∀ s t, possible (fuse s t) → possible s) ↔ (∀ c d, TMValid possible states c → TMValid possible states (append c d)))
~~~

现行回译　若加上材料后每个所得事态都含有原来的某个事态作部分，任意两个事态又都能分别单独表示，合用时得到二者的融合，那么，融合为可能就要求部分也可能，恰好等价于后承在添加材料后仍成立。

**[Read.Brandom.finiteCaveat](systems/parallel/Brandom.md#finitecaveat)**

~~~text
FiniteUp Unusual ∧ Unusual (One 0) ∧ Consequence Unusual (One 2) (One 2) ∧ ¬ Consequence Unusual (Add (One 2) 1) (One 2)
~~~

所读回译　给定的不融贯判准满足任意两有限集间的持续性，单含零已不融贯。从二得二成立，添一为前提却不成立。

T05-063　一致　有限集间扩充保留不融贯，单零不融贯，二推出二，前提加入一后仍推二的断言被否定。

T11-011　一致　持续性只要求有限集间成立。单含零不融贯，从二得二与前提添一后失效也都列明。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F : Type} (bad : Batch F → Prop), FiniteUp bad → ∀ (p q : F), Consequence bad (One p) (One p) ∧ (¬ Consequence bad (Add (One p) q) (One p) ↔ ∃ z, ¬ FiniteBatch z ∧ bad (Add z p) ∧ ¬ bad (Join z (Add (One p) q)))
~~~

现行回译　若不融贯在有限集间向上保持，则从 p 得 p 成立。添 q 为前提后这条后承失效，恰在能找到一个无限检验集，添 p 时不融贯，添 p 和 q 时却融贯。

**[Read.Brandom.foresee](systems/parallel/Brandom.md#foresee)**

~~~text
∀ {S A B : Type} (a : S → A) (b : S → B) (f : S → S) (x y : S), a x = a y → a (f x) ≠ a (f y) → (¬∃ g : A → A, ∀ z, a (f z) = g (a z)) ∧ ((∃ h : A → B → A, ∀ z, a (f z) = h (a z) (b z)) → b x ≠ b y)
~~~

所读回译　若两句可断言条件相同，嵌入同一构造后却有别，单靠原条件便算不出新条件。多给一项若够用，那一项就得能区分两句。

T03-054　一致　两句原条件相同而嵌入后有别，排除仅以原条件为输入的函数。若双输入够用，第二输入必须异值。

T09-072　一致　原条件相同而构造后条件不同，排除了以原条件为唯一输入的函数。若双输入函数能还原，第二项在这两句上须不同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S I A B : Type} (license : S → A) (aux : S → B) (form : I → S → S) (i : I) (x y : S), license x = license y → license (form i x) ≠ license (form i y) → (¬ ∃ g : A → A, ∀ s, license (form i s) = g (license s)) ∧ ((∀ j, ∃ g : A → B → A, ∀ s, license (form j s) = g (license s) (aux s)) → aux x ≠ aux y ∧ ((∀ j, ∃ f : B → A → B, ∀ s, aux (form j s) = f (aux s) (license s)) → ∀ frames u v, license u = license v → aux u = aux v → license (Nest form frames u) = license (Nest form frames v) ∧ aux (Nest form frames u) = aux (Nest form frames v)))
~~~

现行回译　若两句的可断言条件相同，嵌入后却不同，单靠原条件便算不出新条件。若能依 F4 用原条件和一项辅助条件来算，这两句的辅助条件便须有别。若再有 F5，凡两项条件都相同的句子，经相同的有限次嵌入，两项仍都相同。

**[Read.Brandom.gap](systems/parallel/Brandom.md#gap)**

~~~text
(∀ a, Internal ST a a) ∧ ¬ MixCut ST ∧ Internal ST .high .mid ∧ ¬ PreRole ST .high .mid ∧ EndRole ST .high .mid ∧ Internal ST .mid .low ∧ PreRole ST .mid .low ∧ ¬ EndRole ST .mid .low
~~~

所读回译　每值自反，合并背景切失败。高到中是内部后承，只过结论替换。中到低也是内部后承，只过前提替换。

T06-065　一致　逐值内部自反而合并切失败。高到中仅结论替换成立，中到低仅前提替换成立，两步内部后承均在。

T12-052　一致　每值都有内部自反性，合并背景的切不成立。两段都是内部后承，高到中仅结论替换成立，中到低仅前提替换成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F : Type} (v : F → Val) (a b c : F), v a = .high → v b = .mid → v c = .low → (∀ x, Internal (ST v) x x) ∧ ¬ MixCut (ST v) ∧ Internal (ST v) a b ∧ ¬ PreRole (ST v) a b ∧ EndRole (ST v) a b ∧ Internal (ST v) b c ∧ PreRole (ST v) b c ∧ ¬ EndRole (ST v) b c ∧ ¬ Internal (ST v) a c
~~~

现行回译　若甲高、乙中、丙低，每句仍推出自身，合并背景的切却失败。甲到乙是内部后承，可在结论处替换，前提处却不行。乙到丙也是内部后承，可在前提处替换，结论处却不行。甲推不出丙。

**[Read.Brandom.german](systems/parallel/Brandom.md#german)**

~~~text
∀ {T R : Type} (role : T → R) (there en : T → Prop) (e g : T), en e → (∀ x, there x → ¬en x) → there g → role g = role e → ¬there e ∧ (∃ x, there x ∧ role x = role e) ∧ ¬∃ x, there x ∧ en x
~~~

所读回译　被谈的世界没有英语标记，那里却有和我们用的英语样本担当同一作用的标记。示范样本本身不在那个世界中。

T04-049　一致　英语样本因当地没有英语标记而不在当地。给定的当地标记与样本同作用，恰好见证当地存在这样的标记。

T11-101　一致　该世界排除所有英语标记，因而英语样本自身不在其中。给定的当地标记却与样本发挥相同作用。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Token Role : Type} (job : Token → Role) (inside english : Token → Prop) (sample word : Token), english sample → (∀ t, inside t → ¬ english t) → inside word → job word = job sample → (¬ inside sample ∧ (∃ x, inside x ∧ job x = job sample) ∧ (∀ x, inside x → (job x = job sample ↔ job x = job word)))
~~~

现行回译　设所说的世界没有英语用例，那里有一个德语用例同我们展示的英语样本作用相同。英语样本本身在该世界之外。在那里依它找得到相应的用例，改以这个德语用例为样本，依作用挑出的仍是同一批。

**[Read.Brandom.lecture](systems/parallel/Brandom.md#lecture)**

~~~text
∀ read : Nat → Nat, (∀ t, Activated (fun n => n = 305) read t ↔ t = 305) ↔ read 305 = 305 ∧ ∀ t, read t = 305 → t = 305
~~~

所读回译　把五点零五记为第 305 分。若只靠这个读数激活打算，恰在规定时刻激活，等价于那时读对且别时不误报这个读数。

T05-071　一致　激活就是读数为 305，恰在第 305 分激活可拆为该刻读准以及凡报此数必在该刻。

T08-034　一致　激活即读到 305，恰在该时激活既要求当时读对，也排除其他时刻读到相同数。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Context : Type} (observed intended : Context → Context), (∀ c, observed c = c) → (∀ c, intended c = c) → ∀ (plan notice intend act : Context → Prop), (∀ c, plan c → notice c → intend c) → ∀ (here : Context), plan here → observed here = intended here ∧ (notice (observed here) → intend (intended here)) ∧ ((intend here → act here) → ¬ act here → ¬ notice (observed here)) ∧ (notice (observed here) → ¬ act here → intend (intended here) ∧ ¬ (intend here → act here))
~~~

现行回译　所见和所要做的都指向说话时的本人、此刻和此地，因而两处所指相同。若依原定计划，认出时刻就有了当下开讲的意图，那么意图能立即带出行动而仍错过开讲，可见时刻没有认出。若认出了仍未行动，意图便没能带出行动。

**[Read.Brandom.mixing](systems/parallel/Brandom.md#mixing)**

~~~text
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V p, Consequence I X (Add Y p) → Consequence I (Add U p) V → Consequence I (Join X U) (Join Y V)
~~~

所读回译　若不融贯向上保持，由 X 得 Y 或 p，且由 U 和 p 得 V，就能合用 X 和 U，得到 Y 或 V。

T03-091　一致　p 在第一条的结论侧、第二条的前提侧。不融贯向上保持时可切去 p，分别合并余下的前提和结论。

T08-064　一致　不融贯在扩大集合时保持。两次推论中的 p 分居结论侧与前提侧，切去 p 后分别合并两侧其余内容。

现行回译　若不融贯向上保持，由 X 得 Y 中某项或 p，又由 U 和 p 得 V 中某项，就能合用 X 和 U，得到 Y 或 V 中某项。

**[Read.Brandom.modalT](systems/parallel/Brandom.md#modalt)**

~~~text
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I (One (L p)) p
~~~

所读回译　若不融贯在扩充下保留并遵守这条必然引入规则，凡排斥 p 的检验集都排斥必然 p。

T05-051　一致　扩充保留不融贯且必然引入规则成立时，任一检验集添 p 后若不融贯，添必然 p 后也不融贯。

T10-070　一致　展开 Forces 后，若某检验集加入 p 就不融贯，同一个检验集改为加入必然 p 也会不融贯，排斥方向吻合。

现行回译　以 LI 和一般持续性为条件，凡添入 p 就不融贯的检验集，添入「必然 p」也不融贯。因而由「必然 p」能得 p。

**[Read.Brandom.necessitate](systems/parallel/Brandom.md#necessitate)**

~~~text
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I NoItems p → Forces I NoItems (L p)
~~~

所读回译　在相同约定下，若空前提得 p，空前提也得必然 p。

T02-097　存疑　公式以前提 Persists I 和 LI I L 限定必然化，题面未交代“相同约定”所指，无法核实是否包含这两项。

T07-076　一致　把“相同约定”读作不融贯对扩充保持且满足 LI，便得到公式所说的从空前提得 p 到空前提得 L p。

现行回译　给定一般持续性和 LI，凡由空前提可推出的 p，空前提也可推出「必然 p」。

**[Read.Brandom.noncontradiction](systems/parallel/Brandom.md#noncontradiction)**

~~~text
(∀ x, Tolerant (inverse (both x (inverse x)))) ∧ (∃ x, Tolerant x ∧ Tolerant (inverse x) ∧ ¬ Tolerant .low) ∧ ¬ Strict (eitherV .mid (inverse .mid))
~~~

所读回译　用强克莱尼三值表，公式 ¬(A ∧ ¬A) 在 LP 下总有指定值。却有一项与其否定同获指定值而低值结论未获指定值。在 K3 下中值的排中式未获指定值。

T02-016　一致　LP 下矛盾式的否定总获指定，中值与其否定同获指定而低值不获指定。K3 只指定高值，中值排中式失效。

T09-091　一致　宽松指定允许中值，故矛盾的否定总获指定，且中值与其否定同获指定而低值不获。严格指定下中值排中式未通过。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
(∀ x, Tolerant (inverse (both x (inverse x)))) ∧ ¬ (∀ x y, Tolerant x → Tolerant (inverse x) → Tolerant y) ∧ ¬ (∀ x, Strict (eitherV x (inverse x))) ∧ ¬ (∀ x g d, ST id g (Add d (both x (inverse x))) → ST id g d) ∧ ¬ (∀ x g d, ST id (Add g (eitherV x (inverse x))) d → ST id g d)
~~~

现行回译　在强克莱尼三值表上，¬(甲 ∧ ¬甲) 总取非低值。由甲和非甲同取非低值推不出任意乙也不低。排中式不总取高值。在严格至宽容的局部检验中，不能普遍从结论列删去甲 ∧ ¬甲，也不能普遍从前提列删去甲 ∨ ¬甲。

**[Read.Brandom.novel](systems/parallel/Brandom.md#novel)**

~~~text
∀ {S : Type} (R : S → S → Prop) (G C : S → Prop), Conserves R (fun a b => R a b ∨ G a ∧ C b) ↔ ∀ a b, G a → C b → R a b
~~~

所读回译　若新关系只给旧关系增添每个根据到每个后果的直接过渡，没有新增旧句间的过渡恰在这些配对原已全数认可时。

T06-081　一致　新增的是全部根据与后果的配对。扩充后每个过渡都仍获旧关系认可，等价于这些配对早已逐一成立。

T11-047　一致　新关系是旧关系并上全部根据与后果配对。新关系不越出旧关系，恰要求这些配对本就在其中。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S : Type} (old : S → Prop) (before after : S → S → Prop) (ground use result : S), old ground → old result → after ground use → after use result → (after ground use → after use result → after ground result) → ¬ before ground result → after ground result ∧ ¬ Conserves old before after
~~~

现行回译　设根据与后果都是旧语句。现在允许从根据用上这个概念，又从用上这个概念得到后果。若这两步在此处可合用，所得过渡原来又未被认可，现有用法就许可了这一过渡，因而不保守。

**[Read.Brandom.obstruction](systems/parallel/Brandom.md#obstruction)**

~~~text
∀ {A S : Type} (book : Score A S) (opp : S → S → Prop) (presupp : S → Prop) (i j k : A) (x : S), book.entitled i j x → Clears book opp i k x → (¬ Route book opp presupp i j k x ↔ ∃ q u, presupp q ∧ book.commit i k u ∧ opp u q)
~~~

所读回译　在原报告有资格、听者同报告内容无直接冲突时，这条转授路径失败恰好能找出一个依赖条件和一个被归给听者的承诺相冲突。

T02-021　一致　排除资格和直接冲突两项障碍后，路径失败恰等于有一项归给听者的承诺 u 与所需条件 q 冲突。

T07-051　一致　已知报告者有资格且听者的承诺与报告内容相容。转授失败恰在听者的某个承诺与某项所需条件冲突时。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (s : Score P C) (clash : C → C → Prop) (needs : C → Prop) (a b c : P) (p q u : C), s.entitled a b p → Clears s clash a c p → needs q → s.commit a c u → clash u q → s.entitled a b p ∧ Clears s clash a c p ∧ ¬ Route s clash needs a b c p
~~~

现行回译　即使甲认为乙有资格说 p，也没把任何同 p 冲突的承诺归给丙，只要 q 是这条辩护必需的根据、丙的承诺 u 同 q 冲突，丙便无法经此承接乙的资格。

**[Read.Brandom.outside](systems/parallel/Brandom.md#outside)**

~~~text
∀ {P C : Type} (s : Score P C) (m x : P) (p n : C), (∀ j, s.entitled j m p → ¬s.entitled j m n) → (s.entitled m x p ∧ s.entitled m x n) → x ≠ m ∧ ¬ (∀ j z, s.entitled j z p → ¬s.entitled j z n)
~~~

所读回译　若各评判人都不把这两资格同时归给我，而我能同时归给某人，则此人有别于我，并且普遍排斥两项同归任何人的规则不成立。

T03-049　一致　人人都排除把两项资格同归于我，而我同归于 x，故 x 不能是我。这一归属又反驳禁止任何同归的通则。

T12-086　一致　各评判人都不把两资格同归给我，我却同时把它们归给某人。受评者因此有别于我，这次归属也直接推翻普遍排斥。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (s : Score P C) (me witness : P) (p avow silent : C), Excludes s silent avow → (s.entitled me me p → ¬ s.entitled me me silent) → (s.commit me witness silent ∧ s.entitled me witness silent ∧ s.entitled me witness p) → witness ≠ me ∧ ¬ Excludes s silent p ∧ ¬ Inherits s p avow
~~~

现行回译　设我不能同时对 p 和这句否认有资格，却可将这句否认的承诺和资格连同对 p 的资格归给另一位发言人。他便有别于我。这句否认没有普遍排斥对 p 的资格，因而 p 没有继承「我主张 p」的全部不相容项。

**[Read.Brandom.pedro](systems/parallel/Brandom.md#pedro)**

~~~text
let D := fun x : Bool => x = true; let M := fun _ : Bool => True; PreRole Animals D M ∧ EndRole Animals D M ∧ ¬PreRole Animals M D ∧ ¬EndRole Animals M D
~~~

所读回译　在只有驴和另一只非驴哺乳动物的保真解释里，哺乳动物前提可换作驴，驴结论可放宽为哺乳动物。两个反方向都有反例。

T03-074　一致　驴只在真值点成立，哺乳动物在两点都成立。前提可由宽换窄，结论可由窄换宽，两项逆换均被否定。

T09-084　一致　驴只占一个对象，哺乳动物包括两个。保真推论允许前提从哺乳动物收窄到驴、结论从驴放宽到哺乳动物，反向均失败。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F : Type} (r : Seq F), (∀ p, Internal r p p) → MixCut r → ∀ (donkey mammal capybara : F), Internal r donkey mammal → Internal r capybara mammal → ¬ Internal r capybara donkey → PreRole r donkey mammal ∧ EndRole r donkey mammal ∧ ¬ PreRole r mammal donkey ∧ ¬ EndRole r mammal donkey
~~~

现行回译　若每句都推出自身又可合并背景来切，从驴得哺乳动物，从水豚也得哺乳动物却不能得驴，那么以前提驴替哺乳动物、以结论哺乳动物替驴都保留原推论。两个反方向都不通。

**[Read.Brandom.precedent](systems/parallel/Brandom.md#precedent)**

~~~text
∀ {X : Type} (record decide : X → Prop) (n : X), ¬record n → ∃ f g : X → Prop, Answerable record decide f ∧ Answerable record decide g ∧ f n ∧ ¬g n
~~~

所读回译　一个案子从未收在记录中，就有两种分类在旧案上都照原判，在此案却相反。

T06-013　一致　记录外的同一案子在两规则下一真一假，两规则在每一旧案上又都与原判双向相合。

T08-027　一致　两种分类只在已收案上须与原判等值，未收的同一案可由前者肯定而由后者否定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Case Reason : Type} (fits : Reason → Case → Prop) (cited : Case → Prop) (present : Case) (later : Case → Prop), later present → ((∀ r, Account fits (Add cited present) r ↔ Account fits cited r ∧ fits r present) ∧ (∀ r, Account fits later r → fits r present ∧ Account fits (fun c => cited c ∧ later c) r))
~~~

现行回译　一种理由能说明本案与选作先例的各案，恰在它既说得通所选的旧判，又说得通本案。后任若将本案列为先例，能说明其所选各案的理由就须也说明本案，以及前后两次都选中的旧案。

**[Read.Brandom.provenance](systems/parallel/Brandom.md#provenance)**

~~~text
∀ {A : Type} {base : A → Prop} {step : A → A → Prop} {x : A} {n : Nat}, Credit base step x n → ∃ y, base y
~~~

所读回译　只准从起点获得资格或沿链接传递，任一有限的转授证明都能找回至少一处起点。

T05-092　一致　资格或在零步直接取得，或由前一步转来。结论仅要求存在某个起点，未要求起点唯一。

T07-062　一致　资格的零步构造要求起点成立，每一次转授都以较短的资格证明为前提，故任一有限证明都可追溯到起点。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (initial challenged : P → C → Prop) (defer : P → P → C → Prop) (infer : P → C → C → Prop) (a : P) (p : C) (n m : Nat), Credit initial challenged defer infer a p n m → ∃ b q, initial b q ∧ ¬ challenged b q ∧ (n = 0 → a = b) ∧ (m = 0 → p = q)
~~~

现行回译　若一份有限记录起于尚未遭有效质疑的默认资格，此后有 n 次转请、m 次另举理由，就能指出这样的起点。没有转请，起点仍属同一人。没有另举理由，起点仍是同一内容。

**[Read.Brandom.reassertion](systems/parallel/Brandom.md#reassertion)**

~~~text
∀ {X : Type} (f : X → X → Prop), (∀ x y, f x y → Blocks f (fun u => u = y) x) ↔ ∀ x y, f x y → f y x
~~~

所读回译　若曾可凭 x 反对 y，留下 y 单独反对重提的 x 总能奏效，恰当且仅当排斥关系对称。

T01-074　一致　只留下 y 时，能阻止重提 x 就是 y 排斥 x。对每个原先排斥 y 的 x 都如此，恰为对称性。

T10-062　一致　若仅保留 y，阻挡 x 的见证只能是 y 本身。每次由 x 排斥 y 推出这种阻挡，恰是要求 y 反过来排斥 x。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (conflict : A → A → Prop) (x y : A), conflict x y → (Blocks conflict (fun z => z = x) y ∧ (Blocks conflict (fun z => z = y) x ↔ conflict y x) ∧ ((∀ u v, Blocks conflict (fun z => z = u) v → Blocks conflict (fun z => z = v) u) ↔ ∀ u v, conflict u v → conflict v u))
~~~

现行回译　原先凭 A 可反对 B。只凭留下的 B 反对刚重说的 A，恰以 B 排除对 A 的资格为条件。要求对每一对这样的承诺都能在重说时反过来提出异议，就等于要求排斥关系对称。

**[Read.Brandom.reconsider](systems/parallel/Brandom.md#reconsider)**

~~~text
∀ {A : Type} (f : A → A → Prop) (x y : A), f x y → Objection f (fun z => z = x ∨ z = y) ∧ Objection f (fun z => z = y ∨ z = x)
~~~

所读回译　只要有 x 指向 y 的一项排斥，每次在全部承诺中重新寻找有向冲突，先后两种次序都能报告有问题。

T03-059　一致　两种次序列出的集合都含 x 和 y。各自都能取 x 到 y 这同一方向的排斥见证冲突，无须反向排斥。

T08-039　一致　两次列出的承诺集合都有 x 和 y，查找有向冲突都可用 x 排斥 y，无须反向排斥。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (bar : X → X → Prop) (g d : X → Prop), (∀ a, g a ↔ d a) → ((∀ a, Blocks bar g a ↔ Blocks bar d a) ∧ (Objection bar g ↔ Objection bar d) ∧ (∀ x y, g x → g y → bar x y → Objection bar g ∧ Objection bar d ∧ (¬ bar y x → ¬ Blocks bar (fun z => z = y) x)))
~~~

现行回译　给定同一排斥关系，两份记录若逐项包含同样的承诺，那么任取一项，两份记录中都有或都没有能排斥其资格的承诺。整套记录有没有内部冲突，结果也相同。若两项都在，A 排斥 B，两次都有冲突。若 B 不排斥 A，就仍不能单凭 B 反对 A。

**[Read.Brandom.repeated](systems/parallel/Brandom.md#repeated)**

~~~text
∀ {P C : Type} (G : P → P → Prop) (c : P → Batch C) (x y z : P), (∃ a, c x a ∧ ¬c y a) → (∀ p, c x p ↔ c z p) → G x y → ¬G x z → G x y ∧ ¬ Develops G c x y ∧ Sub (c x) (c z) ∧ ¬ Develops G c x z
~~~

所读回译　乙由甲产生但漏掉甲的一项内容，丙尽有甲的内容却无该产生关系。乙丙各只满足一项，依这种读法都未承接甲。

T03-050　有差异　「丙尽有甲的内容」允许丙另有内容。公式用逐项双条件，另要求丙的每项内容也都属于甲。

T07-011　有差异　“丙尽有甲的内容”只要求甲的内容包含于丙。前提用逐项双条件，还要求丙没有甲之外的内容。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (gen : P → P → Prop) (c : P → Batch C), (∀ x y z, gen x y → gen y z → gen x z) → ∀ (x y z other : P), gen x y → gen y z → (∃ p, c x p ∧ ¬ c y p) → Sub (c x) (c z) → (∀ p, c x p ↔ c other p) → ¬ gen x other → ¬ Develops gen c x y ∧ Develops gen c x z ∧ Sub (c x) (c other) ∧ ¬ Develops gen c x other
~~~

现行回译　若甲产生乙、乙产生丙，乙漏去甲的一项内容，丙却包有甲的全部内容，那么乙没有承接甲，丙却承接了甲。另一知觉若同甲内容全同却非甲所生，就虽包含甲的范围，仍没有承接甲。

**[Read.Brandom.roles](systems/parallel/Brandom.md#roles)**

~~~text
∀ {F : Type} (R : Seq F), (∀ x, Internal R x x) → MixCut R → ∀ a b, (PreRole R a b ↔ Internal R a b) ∧ (EndRole R a b ↔ Internal R a b)
~~~

所读回译　若每句支持自身又允许合并背景来切，从甲到乙，恰在任何用乙作前提的好推论都能换上甲，也恰在任何得甲为结论的好推论都能换成得乙。

T02-030　一致　以自推及合并切为前提，甲推乙恰对应前提位置以甲换乙、结论位置以乙换甲，两处方向均吻合。

T08-077　一致　自反与合并切允许用甲替换前提乙、用乙替换结论甲，两种替换各自都与单独从甲推出乙等价。

现行回译　若每句都推出自身，又允许合并两段背景来切，从甲能推出乙，恰在凡用乙作前提的好推论都能换上甲，也恰在凡得甲为结论的好推论都能换成得乙。

**[Read.Brandom.selfReport](systems/parallel/Brandom.md#selfreport)**

~~~text
∀ {P C : Type} (s : Score P C) (a b : P) (p q u : C), (s.commit a b p ↔ s.commit a b u) → (s.commit a b p ∧ s.commit a b q) → (s.commit a b q → ¬s.entitled a b p) → (s.commit a b p → ¬s.entitled a b q) → s.entitled a b u → s.commit a b u ∧ ¬s.entitled a b p ∧ ¬s.entitled a b q ∧ ¬(s.entitled a b u → s.entitled a b p)
~~~

所读回译　按甲的记分，乙承担 p 当且仅当乙承担自述 u。若乙兼负 p、q 两项承诺，任一承诺都使乙失去另一项的资格，且乙有资格作此自述，那么乙承担 u，却既无 p 的资格也无 q 的资格。有资格自述不足以保证有资格承担 p。

T02-064　一致　承诺等值只传到自述的承诺。两项承诺互相排除对方资格，故自述有资格而 p、q 均无资格。

T10-014　一致　承担 p 可推出承担 u，互相排斥的两项承诺分别取消对方的资格。乙有 u 的资格而无 p 的资格。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (s : Score P C) (a b : P) (p q avow : C), (s.commit a b p ↔ s.commit a b avow) → (s.commit a b p ∧ s.commit a b q) → Excludes s q p → Excludes s p q → s.entitled a b avow → s.commit a b avow ∧ ¬ s.entitled a b p ∧ ¬ s.entitled a b q ∧ ¬ Excludes s q avow ∧ ¬ Inherits s avow p
~~~

现行回译　设承担 p 同承担自述相随，p、q 又各排除对另一项的资格。当事人既承担 p 也承担 q，且有资格自述。于是他承担自述，对 p 和 q 都无资格。q 不普遍排斥对自述的资格，自述就未继承 p 的全部不相容项。

**[Read.Brandom.spread](systems/parallel/Brandom.md#spread)**

~~~text
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V, Consequence I X Y → Consequence I (Join X U) (Join Y V)
~~~

所读回译　若不融贯在所有有关扩充下都保留，那么一条成立的后承，任给前提或结论添项仍成立。

T03-010　一致　不融贯从任一集合传到超集时，前提、结论两侧可各并入任意一批内容，后承仍成立。

T10-063　一致　不融贯对所有超集保持是前提。前提集与 U 取并，结论集与 V 取并，两个增补集都可任取。

现行回译　若不融贯在所有扩充下都保持，一条已经成立的后承任给前提或结论添项仍成立。

**[Read.Brandom.superposition](systems/parallel/Brandom.md#superposition)**

~~~text
∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ ¬Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)
~~~

所读回译　成分中有正例也有反例。叠加后正句、负句各有成立根据，它们的合取没有，恒假句也没有。

T04-088　一致　正反两句可以各由不同成分见证。合取需要同一成分既满足又不满足原句，因而同恒假句一样没有见证。

T12-079　一致　叠加的成立条件是有一个成分作证。正句和负句可分别有证，合取却须同一成分兼证，故它与恒假句都不成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (p q : World → Prop), (p .first ∧ ¬ q .first) → (¬ p .second ∧ ¬ q .second) → Plus p ∧ Plus (fun w => ¬ p w) ∧ ¬ Plus (fun w => p w ∧ ¬ p w) ∧ Plus (fun w => p w → q w) ∧ ¬ Plus q ∧ (∀ a b : World → Prop, Plus (fun w => a w ∧ (a w → b w)) → Plus b)
~~~

现行回译　第一世界有 p 而没有 q，第二世界既没有 p 也没有 q。叠加中 p 和非 p 各自成立，合取不成立。p → q 也成立，q 却不成立。若 a 与 a → b 的合取成立，b 一定成立。

**[Read.Brandom.ten](systems/parallel/Brandom.md#ten)**

~~~text
∀ {S : Type} (p q : S → Prop) (x y : S), p x → q y → (∀ z, p z → ¬q z) → x ≠ y ∧ (∃ s, p s) ∧ (∃ s, q s) ∧ ¬ Performable p q
~~~

所读回译　若有去机场的安排和去河边的安排而任何安排都不能同做两事，这两份安排不同，两事各可做到却不可同做。

T04-066　一致　去机场和去河边各有一份可行安排。没有安排能兼做两事，故两份已给的安排不同，也不存在同时满足两事的见证。

T07-044　一致　同一安排不能兼顾两事，故分别实现去机场与去河边的见证必不同。各有见证也保留了两事单独可行。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X Plan : Type} (undertaken entitled : X → Prop) (fulfil : Plan → X → Prop) (airport river : X), undertaken airport → undertaken river → (∀ p, fulfil p airport → ¬ fulfil p river) → (∀ x y, undertaken x → entitled y → Together fulfil x y) → undertaken airport ∧ undertaken river ∧ ¬ Together fulfil airport river ∧ ¬ entitled river ∧ ¬ entitled airport
~~~

现行回译　设两项诺言都已许下，没有一种安排能同时履行。若有资格作出的许诺须能同已许的诺言一并履行，就得出两诺仍都在身，却各自受另一诺所阻，不能对其中任何一个有资格。

**[Read.Brandom.three](systems/parallel/Brandom.md#three)**

~~~text
∀ {a b : Val}, (Internal ST a b ↔ (Strict a → Tolerant b)) ∧ (PreRole ST a b ↔ (Strict a → Strict b)) ∧ (EndRole ST a b ↔ (Tolerant a → Tolerant b))
~~~

所读回译　把前提全取高值时有一项结论不取低值记为好。单句后承从高保到非低。前提替换要求从高保到高，结论替换要求从非低保到非低。

T04-041　一致　严格值指高值，宽容值指非低值。单句后承、前提替换、结论替换依次对应高到非低、高到高、非低到非低。

T11-044　一致　单句从严格到宽容，前提位置从严格到严格，结论位置从宽容到宽容，正合高值与非低值的区分。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F : Type} (v : F → Val) (a b : F), (Internal (ST v) a b ↔ (Strict (v a) → Tolerant (v b))) ∧ (PreRole (ST v) a b ↔ (Strict (v a) → Strict (v b))) ∧ (EndRole (ST v) a b ↔ (Tolerant (v a) → Tolerant (v b)))
~~~

现行回译　任给一个赋值。甲推出乙当且仅当甲高则乙不低。以前提甲替乙保留好推论，当且仅当甲高则乙高。以结论乙替甲保留好推论，当且仅当甲不低则乙不低。

**[Read.Brandom.transport](systems/parallel/Brandom.md#transport)**

~~~text
∀ {F : Type} (good : (F → Prop) → (F → Prop) → Prop) (p q u v : F → Prop), (∀ a b, Robust good p q a b ↔ Robust good u v a b) → ∀ i j a b, Robust good (Join p i) (Join q j) a b ↔ Robust good (Join u i) (Join v j) a b
~~~

所读回译　两项在每种前提和结论的添加下同成同败，先给它们添上同一对材料，以后仍同成同败。

T06-017　一致　原来对所有增添的前提和结论结果相同，先给双方各加同一对材料后，再任意增添仍须结果相同。

T11-097　一致　先并入同一对材料，再任意追加材料，等于一次并入两批的并集，故原来的同成同败继续保持。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F : Type} (ok h k : (F → Prop) → (F → Prop) → Prop), (∀ x y, Range ok h x y ↔ Range ok k x y) → ∀ (a b x y : F → Prop), Range ok (Extend h a b) x y ↔ Range ok (Extend k a b) x y
~~~

现行回译　两组候选推论若有相同的反事实稳定范围，给两组里的每一项先添入同样的前提和结论，再检验任意一对添项，仍会同时通过或同时不通过。

**[Read.Brandom.triangle](systems/parallel/Brandom.md#triangle)**

~~~text
∀ {T U : Type} (k : T → U) (a b : T), TwoFeatures (k a) (k b) ↔ k a ≠ k b
~~~

所读回译　只问是否能选出两个处处互斥的谓词，分别适用于两次指示所依的单位，恰在两个单位有别时能选出。

T05-067　一致　互斥谓词分别适用于两单位即排除同一单位，反之单位有别时可分别用与各自相等作谓词。

T12-037　一致　互斥的两谓词若分别适用于两次所指，所指就须有别。反过来可分别用「等于前一单位」和「等于后一单位」作谓词。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T U : Type} (anchor : T → U) (refersBack : T → T → Prop) (triangular circular : U → Prop), (∀ u t, refersBack u t → anchor u = anchor t) → (∀ x, triangular x → ¬ circular x) → ∀ (here that : T), Recollect refersBack here that → triangular (anchor here) → anchor that = anchor here ∧ ¬ circular (anchor that)
~~~

现行回译　若每一回指都保留前项所指，三角和圆又不能同属一个单位，那么最初所指是三角的，沿这条链回指所得的仍是原来那一项，也就不是圆的。

**[Read.Brandom.twoAssessors](systems/parallel/Brandom.md#twoassessors)**

~~~text
∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse j x) ∧ (¬book.endorse j x → i ≠ j)
~~~

所读回译　两位记分人对某人的承诺及资格看法相同，第一位作了知识归属。第二位是否也这样归属取决于其本人是否承接同一内容。若不承接，两人有别。

T06-096　一致　两位记分人对同一人的承诺和资格判断一致，第一位已归属知识。第二位也这样归属恰须自己承接，否则两人有别。

T07-039　一致　两位记分人都把同一承诺和资格归给 k。第二位能否归属知识便只取决于自己是否认可，若不认可就与第一位有别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (s : Score P C) (a d b : P) (p : C), (s.commit a b p ∧ s.entitled a b p) → (s.commit d b p ∧ s.entitled d b p) → ((TakesToKnow s a b p ↔ TakesToKnow s d b p) ↔ (s.endorse a p ↔ s.endorse d p))
~~~

现行回译　若两位记分人都把对 p 的承诺和相应资格归给报告者，他们在是否称报告者知道 p 上一致，当且仅当他们在自己是否承认 p 上一致。

**[Read.Brandom.walking](systems/parallel/Brandom.md#walking)**

~~~text
∀ {X : Type} (a b : X), a = b → ∀ walk move : X → Prop, (∀ x, walk x → move x) → (∃ x, move x ∧ ¬walk x) → (∀ f : X → Prop, f a ↔ f b) ∧ (∀ x, walk x → move x) ∧ ¬ (∀ x, move x → walk x)
~~~

所读回译　若两名已经给定同一对象，在外延框架里可正反替换。若走路必移动且有不靠走路移动者，谓词推论没有普遍逆向。

T02-006　一致　两名同指，则每个谓词在二者上等值。走路推出移动是前提，移动而不走的见证排除普遍逆向。

T09-086　一致　同一对象的两个名称在任意谓词下同真同假。走路推出移动，而有移动却不走路的实例，排除了谓词推论的逆向。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T F : Type} (allowed : F → T → Prop) (postmaster franklin inventor : T) (walk move : F), Interchange allowed postmaster franklin → Interchange allowed franklin inventor → (∀ t, allowed walk t → allowed move t) → (∃ t, allowed move t ∧ ¬ allowed walk t) → Interchange allowed postmaster inventor ∧ (allowed walk inventor → allowed move postmaster) ∧ ¬ (∀ t, allowed move t → allowed walk t)
~~~

现行回译　若首任邮政总长同富兰克林、富兰克林同双焦眼镜发明者各自在所论句框中可以互换，首尾也可互换。若走路都算移动，却有移动而未走路的情形，就能从发明者走了路推出邮政总长移动了，不能普遍从移动反推走路。

**[Read.Brandom.weakening](systems/parallel/Brandom.md#weakening)**

~~~text
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → CT R → ∀ g a b, R g a → R (Add g b) a
~~~

所读回译　包含、双向条件式规则和共用背景的单项切同时成立，那么任意添加一条前提不会丢掉原结论。

T03-043　一致　双向规则把加前提与推出条件式联系起来。连同包含和同背景切，结论是任加一项仍能推出原句。

T12-022　一致　包含、双向条件式规则和共用背景的切均为前提。若原背景能推出 a，任添一项 b 后仍能推出 a。

现行回译　若前提中的每句都能推出，添前提与引入条件句可双向换写，又可在相同背景下切去已得的一项结论，则由 Γ 得 A 后，任添一句 B 仍得 A。

**[Read.Brandom.window](systems/parallel/Brandom.md#window)**

~~~text
glass.entitled .judge .source .colour ∧ glass.endorse .judge .plain ∧ Clears glass conflicts .judge .listener .colour ∧ ¬ Route glass conflicts (fun x => x = .plain) .judge .source .listener .colour ∧ Route glass conflicts (fun _ => False) .judge .source .listener .colour
~~~

所读回译　甲承认乙报色有资格，自己承认玻璃无色，归给丙的说法同颜色本身相容。列入无色这一必要条件时援引受阻，漏列时放行。

T02-038　一致　甲认定乙有报色资格，自己承认无色。丙的承诺仅冲突于无色，故有无这项依赖决定转授是否受阻。

T07-071　一致　甲认可无色并给乙报色资格。甲归给丙的着色承诺与报告相容，却与无色冲突，故是否列入无色确实改变转授结果。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P C : Type} (s : Score P C) (clash : C → C → Prop) (needs : C → Prop) (judge source listener : P) (colour plain tinted : C), s.entitled judge source colour → Clears s clash judge listener colour → needs plain → clash tinted plain → s.endorse judge plain → Clears s clash judge judge plain → s.commit judge listener tinted → s.endorse judge plain ∧ ¬ s.commit judge judge tinted ∧ s.entitled judge source colour ∧ Clears s clash judge listener colour ∧ ¬ Route s clash needs judge source listener colour
~~~

现行回译　设甲认为乙有资格报色，丙的承诺也与颜色本身相容。甲认玻璃无色，对自己也没有记入与无色冲突的承诺。甲没有把有色记在自己名下，却把它记在丙名下，丙就不能凭乙这次观察为报色作保。

**[Read.Brandom.witnessExtension](systems/parallel/Brandom.md#witnessextension)**

~~~text
∀ {F : Type} (small I : Batch F → Prop), (∀ X, I X ↔ ∃ Y, small Y ∧ Sub Y X ∧ I Y) → Persists I
~~~

所读回译　若任一集不融贯恰在它含某个小而不融贯的子集，那么所有扩充都保持不融贯。

T02-008　一致　不融贯集所含的小见证在任一扩充中仍是子集，故由双条件可得不融贯向上保持。

T07-001　一致　原集中的小而不融贯的子集在扩充后仍是子集，正好见证不融贯的保持。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F : Type} (bad : Batch F → Prop), FiniteUp bad → ((∀ x, FiniteBatch x → (ByWitness bad x ↔ bad x)) ∧ Persists (ByWitness bad) ∧ (∀ other, Persists other → (∀ x, FiniteBatch x → bad x → other x) → ∀ x, ByWitness bad x → other x))
~~~

现行回译　这样延伸，在有限集上恰好保留原判，对一切扩充都保持不融贯。一切保留有限集原有不融贯判断且在扩充下保持的判准，都得承认这个延伸所判的不融贯。

**[Read.Carnap.added](systems/parallel/Carnap.md#added)**

~~~text
∀ {W : Type} (i j : W → Prop) (w : W), (excludes (fun x => i x ∧ j x) w ∧ ¬ excludes i w) ↔ i w ∧ ¬ j w
~~~

所读回译　合起来才排除、原先没有排除的，恰是满足 i 却不满足 j 的那些状态。

T05-015　一致　合取被排除且 i 未被排除，逐个状态展开即 i 成立、j 不成立，双向均保留。

T11-036　一致　合起来排除就是不同时满足 i 和 j，原先未排除意味着满足 i，两项合起来恰得 i 成立且 j 不成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W A : Type} (i j : W → Prop) (measure : (W → Prop) → A) (plus : A → A → A), (∀ p q : W → Prop, (∀ w, p w → ¬ q w) → measure (fun w => p w ∨ q w) = plus (measure p) (measure q)) → ((∀ w, (excludes (fun x => i x ∧ j x) w ∧ ¬ excludes i w) ↔ excludes (fun x => i x → j x) w) ∧ measure (excludes (fun x => i x ∧ j x)) = plus (measure (excludes i)) (measure (excludes (fun x => i x → j x))))
~~~

现行回译　新增的恰是条件句「若 i 则 j」排除的状态。它们与 i 原来排除的状态没有重合。若度量对不相交的内容可加，合取的量就等于 i 的量加上这句条件句的量。

**[Read.Carnap.addsEvidence](systems/parallel/Carnap.md#addsevidence)**

~~~text
∀ {M : Type} (b s q : M → Prop), ((∃ m, b m ∧ s m) ∧ (∀ m, b m → s m → q m) ∧ ¬ (∀ m, b m → q m)) ↔ ((∀ m, b m → s m → q m) ∧ ∃ i j, (b i ∧ s i ∧ q i) ∧ (b j ∧ ¬ s j ∧ ¬ q j))
~~~

所读回译　在背景加新假设推出观察句的条件下，合起来相容且背景不独自推出，等价于背景容许新假设和观察都真的情形，也容许两者都假的情形。

T03-037　一致　两侧都要求背景和新假设合推观察。相容给出同真例，背景单独推不出观察则给出新假设和观察同假例。

T07-007　一致　两边共用背景加新假设推出观察的条件。背景下观察为假的反例必也使新假设为假。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (bg m o : W → Prop), (Contributes bg m o ↔ (∀ w, bg w → m w → o w) ∧ ∃ u v, (bg u ∧ m u ∧ o u) ∧ (bg v ∧ ¬ m v ∧ ¬ o v)) ∧ (∀ a b : W → Prop, (∀ w, bg w ↔ a w ∧ b w) → Separate (fun w => m w ∧ b w) (fun w => a w → o w) → ¬ Contributes bg m o) ∧ (∀ m₁ m₂ m₂' : Int, ∀ s : Prop, m₂' = m₂+1 → (m₁ = 5 → s) → m₁ = m₂' → m₂ = 4 → s)
~~~

现行回译　D1(c)–(e) 要求添入 Sₘ 后能推出 Sₒ，且背景有两个模型，分别使这两句同真和同假。若背景能分作 a 和 b，且 Sₘ 与 b 的合取只有在自身逻辑假或「若 a 则 Sₒ」逻辑真时才蕴涵该条件句，便不可能满足这三条。若准将 M₁＝M′₂ 写入 Sₖ，则依 A₂、C₁，由 M₂＝4 即可推出 Sₒ。

**[Read.Carnap.admissible](systems/parallel/Carnap.md#admissible)**

~~~text
∀ b : Bool, Selects (prefer b)
~~~

所读回译　给定优先对象，它满足条件就选它，否则选另一个。非空时必取到成员，同外延时总取同一个。

T05-014　一致　优先项按是否满足条件决定去留，选择规则的两项正是非空时取成员和同外延同取值。

T10-032　一致　优先项符合就选它，否则转取另一个布尔值。两个条件若逐点同判，对优先项的检验也相同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (a : T), Selects (pick a) ∧ ∀ p : T → Prop, p a → pick a p = a
~~~

现行回译　先任指域中一项 a。凡含 a 的外延就选 a。其余非空外延按经典选择各取一项，空外延返回 a。由此得到的函数满足两条公理，而且在所有含 a 的外延上都取 a。

**[Read.Carnap.allSamples](systems/parallel/Carnap.md#allsamples)**

~~~text
∀ {S X : Type} (allowed : S → Prop) (P Q : S → X → Prop), (∀ s, allowed s → ∀ x, P s x ↔ Q s x) ↔ ∀ sample : S → X → Prop, (∀ s x, sample s x → allowed s) → ((∃ s x, sample s x ∧ P s x) ↔ ∃ s x, sample s x ∧ Q s x)
~~~

所读回译　每种许可情形中逐物同外延，等价于每份只取许可情形的样本对有没有符合项给出相同结果。

T06-045　一致　样本只含许可情形和其中的对象。任取此类样本，符合项的有无总一致，恰等于逐情形逐物同外延。

T11-012　一致　样本内的情形都须许可。任意这种样本对有无实例同判，取单个情形与对象即可还原逐点同判。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P H S : Type} (good : P → H → Prop) (vision : P → S) (dim : P → H → S → Nat), (∀ p h, good p h → ∀ s, dim p h s = 5 ↔ s = vision p) ↔ (∀ p h, good p h → dim p h (vision p) = 5) ∧ (∀ p h k, good p h → good p k → ∀ s t, dim p h s = 5 → dim p k t = 5 → s = t)
~~~

现行回译　让感官正常且无色盲的观察者走过世界，撇开特别不利的观察条件。每条路线上恰好只有视觉的质序是五维的，这等价于下面两项要求。每条路线上视觉的质序都是五维。任取两条路线，凭五维的质序认出的总是同一种感觉。

**[Read.Carnap.analogy](systems/parallel/Carnap.md#analogy)**

~~~text
∀ k : Nat, misses true true false < misses true false false ∧ misses true false false < misses false false false ∧ ∀ x y z, 0 < misses x y z → nextQ 1 (if misses x y z = 0 then 1 else 0) k = (k,8*(1+k))
~~~

所读回译　相对三个特征全有的目标，依次看只具前两项、只具第一项和一项都不具备的样本，所缺特征的数目严格增加。对每个自然数参数 k，若唯一的样本至少缺一项，原式给目标的预测一律记作分子 k、分母 8(1＋k)。

T03-039　一致　三例所缺数为 1、2、3。单个样本只要有缺项，命中数即为零，代入 nextQ 得到 (k,8(1+k))。

T11-060　一致　三个样本依次缺一、二、三项。单一样本只要有所缺，命中数就取零，代入所得分子分母正合中文。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (a b : Nat), 0 < b → ((∀ s t n d : Nat, 0 < d → (n * (factorial s * factorial t) = d * (factorial (s+1) * factorial (t+1)) ↔ n = d * ratio s t)) ∧ ratio 50 50 = 2601 ∧ ratio 100 0 = 101 ∧ ratio 100 0 < ratio 50 50 ∧ (∀ u r m, 0 < r → 0 < m → ratio (u+r+m) u < ratio (u+r) (u+m)) ∧ fewer q₈ q₄ ∧ fewer q₄ q₂ ∧ fewer q₂ q₁ ∧ 0 < 8*(b+a) ∧ ∀ q, (q = q₂ ∨ q = q₄ ∨ q = q₈) → predictQ₁ a b q = (a,8*(b+a)))
~~~

现行回译　取两类的 s!/(s＋1)! 的乘积再取倒数，约去阶乘，得到 (4)。P₂、P₃ 将原有确证度分别乘 2601、101。两类样本量从 u＋r＋m、u 改为 u＋r、u＋m，r 和 m 为正时乘数增大。再按旧 λ 公式，只看一个样本，属 Q₂、Q₄ 或 Q₈ 时，预测下一项属 Q₁ 的值同为 a/\[8(b＋a)\]，其中 λ＝a/b。

**[Read.Carnap.burnt](systems/parallel/Carnap.md#burnt)**

~~~text
∀ {I : Type} (wet sol : I → Prop), (∀ i, ¬ wet i) → (∀ i, wet i → sol i) ∧ Trial wet sol True ∧ Trial wet sol False
~~~

所读回译　从来没有入水，每次入水都溶解的条件句就成立。把可溶判真或判假都符合此物的带条件双向式。

T02-069　一致　任何试次都不入水，入水推出溶解便处处成立。双向式也受入水条件限制，可溶取真假都符合。

T08-042　一致　没有入水时，每一处的前件都假。无论是否判为可溶，受入水条件限制的双向式都成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X T S : Type} (dip dissolves : X → T → Prop) (mat : X → S) (stick : X), (∀ t, ¬ dip stick t) → ((∀ t, dip stick t → dissolves stick t) ∧ (∀ d : Prop, Trial (dip stick) (dissolves stick) d) ∧ (∀ soluble, Trials dip dissolves mat soluble → (∃ y t, mat y = mat stick ∧ dip y t ∧ ¬ dissolves y t) → ¬ soluble (mat stick)) ∧ ((∃ p, Trials dip dissolves mat p) → ∀ x, (∀ y, mat y = mat x → ∀ t, ¬ dip y t) ↔ ∀ d : Prop, ∃ p, Trials dip dissolves mat p ∧ (p (mat x) ↔ d)))
~~~

现行回译　火柴从未入水，定义 D 的右边便真，R 则容许可溶和不可溶两种解释。若同种材料的可溶性相同，且有同种木料入水而未溶，便能据 R 判火柴不可溶。只要这一套还原句和定律相容，一种材料仍容许两种解释，恰在它制成的物件从未有一件入过水时。

**[Read.Carnap.closure](systems/parallel/Carnap.md#closure)**

~~~text
∀ {S : Type} (A B : S → Prop) (R : S → S → S → Prop) (q : S), Derivable A B R q ↔ ∀ K : S → Prop, (∀ x, A x → K x) → (∀ x, B x → K x) → (∀ x y z, R x y z → K x → K y → K z) → K q
~~~

所读回译　可从原句和前提出发按规则得到 q，当且仅当每个含原句、含前提、对一步规则封闭的类都收 q。前提为空就只从原句出发。

T03-004　一致　q 可导恰指每个含原句和前提且对二前件规则封闭的类都含 q。前提为空时，包含前提的条件自动满足。

T09-078　一致　每个候选类都须包含两类起点并对二前提规则封闭。属于所有这样的类等价于可推导，前提为空时相应要求自动满足。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S : Type} (ax prem : S → Prop) (rule : List S → S → Prop) (q : S), Derivable ax prem rule q ↔ ∀ v : S → Prop, (∀ s, ax s → v s) → (∀ s, prem s → v s) → (∀ xs s, rule xs s → (∀ t, t ∈ xs → v t) → v s) → v q
~~~

现行回译　q 是某个有限推导的末句，当且仅当每个含初始句、含前提且对直接推理封闭的类都含 q。正向逐行推。反向把各输入句的有限推导前后接起来，补上新的一行，所有可导句就成了一个封闭类。

**[Read.Carnap.conditionalAct](systems/parallel/Carnap.md#conditionalact)**

~~~text
utilitySum 10 10 4 0 < utilitySum 10 10 5 0 ∧ utilitySum 9 1 4 0 > utilitySum 1 9 5 0
~~~

所读回译　先一律按二十次十次有利，成功收益五优于四。再按各自十次中甲九次有利、乙一次有利，收益四的甲反而领先。

T03-031　一致　按十次成功、十次失利计算得 40\<50，改用各自十次中的九次与一次成功，比较变为 36\>5。

T07-061　一致　不利时收益均为零。各有十次有利时总收益四十低于五十，改为九次对一次时三十六高于五。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W A S : Type} (states : List S) (utility : A → S → Int) (cred : S → (W → Prop) → Int) (knowledge : W → Prop) (act : A → W → Prop), (∀ p q r d f (e g : W → Prop), update p q d e → update q r f g → update p r f (fun w => e w ∧ g w)) ∧ (∀ a, actValue states utility cred (assumingAct knowledge act a) a - actValue states utility cred knowledge a = expectation (utility a) (fun s => cred s (assumingAct knowledge act a) - cred s knowledge) states) ∧ ((∀ a s, s ∈ states → cred s (assumingAct knowledge act a) = cred s knowledge) → ∀ a, (∀ b, actValue states utility cred (assumingAct knowledge act b) b ≤ actValue states utility cred (assumingAct knowledge act a) a) ↔ ∀ b, actValue states utility cred knowledge b ≤ actValue states utility cred knowledge a) ∧ (∀ u v : Nat, 0 < v → 0 < u+v ∧ (0 ≤ expectation (bet u v) forecastWeight [.rain,.dry] ↔ u ≤ 4*v) ∧ (u ≤ 4*v ↔ 5*u ≤ 4*(u+v)))
~~~

现行回译　用两份观察逐次更新，等于用两者的交一次更新。再假定实行某行动，这项行动的期望效用便按各状态概率的变化乘相应效用的和而改变。各项信度不变时，最优行动也不变。明早下雨的信度取五分之四，双方各出 u、v，v 为正，则押下雨的净得期望非负恰在 u 不超过 4v 时，亦即 u 占总赌注的比例不超过五分之四。

**[Read.Carnap.conflict](systems/parallel/Carnap.md#conflict)**

~~~text
∀ {S W : Type} (V : S → W → Prop) (before after : S → Prop) (n : S), (¬ ∃ w, V n w ∧ ∀ s, before s → V s w) → (∃ w, ∀ s, after s → V s w) → ¬ after n ∨ ∃ s, before s ∧ ¬ after s
~~~

所读回译　新句连同旧句全体没有共同成立情形，留下的句子却有，就必少了新句或至少一条旧句。

T04-053　一致　新句与所有旧句无共同见证，保留下来的句子却有共同见证，故要么未留新句，要么至少漏掉一条旧句。

T09-026　一致　若新句和每条旧句都还在，留下各句的共同见证也会同时满足新旧全体，与首个条件矛盾。

现行回译　若新句与全部旧句没有共同成立的情形，而复查后保留的句子有，就必有新句未获保留，或至少一条旧句已被撤回。

**[Read.Carnap.conservative](systems/parallel/Carnap.md#conservative)**

~~~text
∀ {B F : Type} [Nonempty F] (S : B → F → Prop) (q : B → Prop), (∀ b f, Bridge S b f → q b) ↔ ∀ b, q b
~~~

所读回译　在理论解释类型非空时，每个满足桥接条件的解释都使纯观察句真，当且仅当所有观察解释都使它真。

T02-049　一致　理论解释非空时，每个观察解释都能配到满足桥接的解释。结论只看观察端，故两种全称判断等价。

T12-025　一致　理论解释类型有元素时，能扩充的观察解释可选其扩充，不能扩充的也满足桥接蕴涵，故两边覆盖同样的观察解释。

现行回译　候选解释的范围非空时，每种观察解释都能扩成满足 A\_T 的解释。所以，只从 A\_T 能推出的不含理论词的句子，恰是对所有观察解释都真的那些句子。

**[Read.Carnap.crossed](systems/parallel/Carnap.md#crossed)**

~~~text
∃ C : Bool → Bool → Prop, (∃ y, C true y) ∧ (∃ x, C x false) ∧ ¬ C true false
~~~

所读回译　第一项取真能配成合格一对，第二项取假也能配成合格一对。但两项拼在一起不合格。

T05-026　一致　真作首项和假作次项可各自找到搭档，但指定的真假组合恰被关系排除。

T07-086　一致　首位为真和次位为假各自有配对见证，合为真、假这一对却被排除，所以两次配对的见证必然不同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {O : Type} {n : Nat} {V : Fin n → Type} (tc : O → (∀ i, V i) → Prop) (o : O) (eps : ((∀ i, V i) → Prop) → (∀ i, V i)), Selects eps → ∀ (get : ∀ i, (V i → Prop) → V i), (∀ i, Selects (get i)) → (components get (eps (tc o)) = eps (tc o) ∧ (Ramsey tc o ↔ tc o (components get (eps (tc o)))))
~~~

现行回译　按式 (16) 定义各项，再把各项合回去，所得仍是式 (15) 选取的那一组。有满足 TC 的整组对象，当且仅当这些分项合在一起满足 TC。

**[Read.Carnap.differentClaims](systems/parallel/Carnap.md#differentclaims)**

~~~text
∃ p q : Bool → Prop, (∀ w, p w ↔ q (!w)) ∧ (∃ w, excludes p w ∧ ¬ excludes q w) ∧ ∃ w, excludes q w ∧ ¬ excludes p w
~~~

所读回译　对调两种状态后两句相合，各有被自己排除而他句不排除的状态。

T04-061　一致　第一项把一边的状态翻转后逐一比较。后两项各找一个状态，让两句中恰有一句排除它，且方向互换。

T12-030　一致　状态取反后两句等值。排除是该句在该状态为假，两个存在项分别给出只有其一为假的两种方向。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W S V : Type} (holds : S → W → Prop) (amount : S → V) (le : V → V → Prop), (∀ x y, le x y → le y x → x = y) → (∀ i j, (∀ w, excludes (holds j) w → excludes (holds i) w) → le (amount j) (amount i)) → ((∀ i j, (∀ w, excludes (holds i) w ↔ excludes (holds j) w) → amount i = amount j) ∧ (∀ i, (∀ w, ¬ holds i w) → ∀ j, le (amount j) (amount i)))
~~~

现行回译　若两个句子排除的状态逐一相同，各自的信息量就都不小于对方，故二者等量。逻辑假的句子排除所有状态，它的量也就不小于任何一句的量。

**[Read.Carnap.dimensions](systems/parallel/Carnap.md#dimensions)**

~~~text
∀ D p : Nat, 3 ≤ p → D = p + 1 → 4 ≤ D ∧ (D = 4 ↔ p = 3)
~~~

所读回译　最大值 p 至少为三，决定度为一，因而总维数至少为四。恰为四还要求 p 恰为三。

T03-035　一致　总维数固定为 p 加一，p 至少为三给出下界四。取到此界与 p 取三可互相推出。

T07-013　一致　总维数比 p 多一且 p 至少为三，故下界为四。在此等式下 p 为三既必要又足以取到四。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (free : Nat → Prop) (g p D k : Nat), free g → 3 ≤ g → LargestFree free p → D = p+k → (3 ≤ p ∧ k+3 ≤ D ∧ (k = 1 → 4 ≤ D ∧ (D = 4 ↔ p = 3)))
~~~

现行回译　由 g 这一项就得 p 至少为三。若决定度为 k，则 D 至少为 k＋3。选定齐次一阶的决定关系，D 就至少为四，恰为四当且仅当 p 为三。

**[Read.Carnap.drawings](systems/parallel/Carnap.md#drawings)**

~~~text
∃ A H U : Bool → Prop, (∃ x, A x ∧ H x) ∧ (∀ x, A x → ¬ U x) ∧ (∀ x, A x → (H x ↔ H x ∨ U x)) ∧ ∃ y, ¬ A y ∧ (H y ∨ U y) ∧ ¬ H y
~~~

所读回译　有真马而没有真实独角兽时，两读可在全部实物上一致，在一个非现实样例上分开。

T06-070　一致　存在现实的马且现实中无独角兽，故两读在实物上相合。另一个非现实对象满足析取而不满足马这一项。

T10-033　一致　实物中有马而无独角兽，故“马”与“马或独角兽”在实物上同判。另有一个非实物满足后者却不满足前者。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (actual horseP unicorn : D → Prop), (∀ x, actual x → ¬ unicorn x) → ∀ (pictured : D), unicorn pictured → ¬ horseP pictured → (¬ actual pictured ∧ ∀ yes no : Prop, (supportsEntry yes no (horseP pictured ∨ unicorn pictured) ↔ yes) ∧ (supportsEntry yes no (horseP pictured) ↔ no))
~~~

现行回译　以图中所设想的独角兽为例，按两项译义把它归在独角兽中而排除在马外。它不在上述实物范围里。肯定应答给「马或独角兽」添一例支持，否定应答给「马」添一例支持。

**[Read.Carnap.fireCover](systems/parallel/Carnap.md#firecover)**

~~~text
∀ N p : Nat, 2 < N → ∃ L : Nat, N - 1 > 1 ∧ N*p < 1*L ∧ 1*L < N*(p+1)
~~~

所读回译　N 大于二，N 个等权情形中只有一个着火，无火比着火更可能。任给非负整数保费 p，都可取一个非负整数损失额，使平均损失严格落在 p 与 p 加一之间。

T06-077　一致　无火有 N−1 种情形，多于着火的一种。先定情形数和保费，再取损失额，使它除以 N 后严格落在 p 和 p+1 之间。

T12-001　一致　一项着火留下 N−1 项无火，N 大于二使后者占多。两个严格不等式同除以 N，得到平均损失处在 p 与 p+1 之间。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (w v : Nat) (a b c d : Int), (w:Int)*a + (v:Int)*b > (w:Int)*c + (v:Int)*d ↔ (w:Int)*(a-c) > (v:Int)*(d-b)
~~~

现行回译　火灾、未失火的概率权重为 w、v，投保时两项效用为 a、b，不投保时为 c、d。投保的期望效用较高，当且仅当火灾时投保所增的效用乘 w，大于未失火时投保所减的效用乘 v。

**[Read.Carnap.firmness](systems/parallel/Carnap.md#firmness)**

~~~text
∃ x y : Nat, x ≤ 20 ∧ y ≤ 7 ∧ y ≤ x ∧ x-y ≤ 13 ∧ Gained x 20 y 7 ∧ ¬ AboveHalf y 7 ∧ AboveHalf (7-y) 7 ∧ ¬ Gained (20-x) 20 (7-y) 7
~~~

所读回译　二十个等权情形中保留七个。一假设所占比例提高却不过半，其否定过半却没有提高。两种计数可在同一次筛选实现。

T04-089　一致　保留的正例不多于原数且剔除的正例至多十三，保证筛选可实现。正例占比提高却不过半，余下反例过半却未提高。

T10-018　一致　保留的 y 个正例来自原有 x 个，剔除的正例最多十三个。正反两种比例的变化与过半判断共用这次筛选。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (p x y p' : Int), (0 < x - p ↔ p < x) ∧ (x - p > y - p ↔ x > y) ∧ (x - p > y - p' ↔ x - y > p - p') ∧ (0 < p → (x*p > y*p ↔ x > y))
~~~

现行回译　先前概率为 p，后来为 x，增量为正恰在 x 大于 p 时。比较 x 与 y，若同减 p，次序不变。若各减 p 和 p′，前者增加得更多恰在 x－y 大于 p－p′ 时。以相同的正数 p 为分母比较两项比值，次序也不变。

**[Read.Carnap.horse](systems/parallel/Carnap.md#horse)**

~~~text
∀ {D : Type} (A H U : D → Prop), (∀ x, A x → (H x ↔ H x ∨ U x)) ↔ ∀ x, A x → U x → H x
~~~

所读回译　实有范围内两种译法同用，当且仅当实有事例中凡独角兽也都算马。

T06-026　一致　在实有对象上，“马”与“马或独角兽”逐项等值，正好排除了实有独角兽落在马之外的情形。

T07-026　一致　在 A 的范围内，马与马或独角兽外延相同的唯一额外要求，就是其中每只独角兽也属马。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (actual horseP unicorn goblin : D → Prop), (∀ x, actual x → ¬ unicorn x) → (∀ x, actual x → ¬ goblin x) → (∀ x, actual x → ∀ yes no : Prop, (supportsEntry yes no (horseP x) ↔ supportsEntry yes no (horseP x ∨ unicorn x)) ∧ (supportsEntry yes no (unicorn x) ↔ supportsEntry yes no (goblin x)))
~~~

现行回译　若实际没有独角兽和小妖精，对于每件实物，无论肯定还是否定，用「马」所得的应答依据同用「马或独角兽」一样。把「独角兽」与「小妖精」对调也不会改变任何这样的依据。

**[Read.Carnap.jack](systems/parallel/Carnap.md#jack)**

~~~text
∀ {A : Type} (x : A), (∀ B M : A → Prop, (∀ y, B y → ¬ M y) → B x → ¬ M x) ∧ ¬ (∀ B M : A → Prop, B x → ¬ M x)
~~~

所读回译　遵守排斥公设的每个解释都排除杰克既 B 又 M，放开对解释的限制就做不到。

T01-092　一致　满足排斥公设时可对杰克直接应用，撤掉公设则可选两谓词都适用于杰克的解释，故不再普遍有效。

T12-033　一致　全域排斥公设可直接用于杰克。去掉公设后存在两个谓词都适用于他，否掉了对所有解释的断言。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (fido jack : X), (∀ black : X → Prop, black fido ∨ ¬ black fido) ∧ ¬ (∀ b m : X → Prop, b jack → ¬ m jack) ∧ (∀ b m : X → Prop, (∀ x, b x → ¬ m x) → b jack → ¬ m jack) ∧ (∀ raven black : X → Prop, (∀ x, raven x → black x) → (raven fido → black fido) ∧ (raven fido ∧ black fido ↔ raven fido)) ∧ (∀ warmer : X → X → Prop, (∀ x y z, warmer x y → warmer y z → warmer x z) → (∀ x, ¬ warmer x x) → ∀ x y, warmer x y → ¬ warmer y x)
~~~

现行回译　任取「黑」的外延，菲多那句排中式都成立。任取 B、M 则可把杰克同时列入两者。采用 P₁ 就有杰克若 B 便非 M。采用 P₂，R a 蕴涵 Bl a，二者的合取同 R a 等价。若「比……暖」可传递且反自反，则甲比乙暖就排除乙比甲暖。

**[Read.Carnap.lastUnit](systems/parallel/Carnap.md#lastunit)**

~~~text
(64 : Nat) = 2^6 * (64-63) ∧ (64 : Nat) = 2^5 * (64-62) ∧ ¬ ∃ n : Nat, 64 = 2^n * (64 - 64)
~~~

所读回译　剩一项时比为二的六次方，剩两项时为二的五次方，剩零项时再没有自然数指数能以这个乘法等式表达该比。

T02-062　一致　以六十四为总数，余一、余二时乘数分别为二的六次方与五次方。余零时任意次幂乘零都得不到六十四。

T10-049　一致　剩一和剩二分别与二的六次方和五次方相乘得六十四。余数为零时，任何自然数次幂乘零都得不到六十四。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
(∀ m, m+2 < 64 → 0 < units (m+2) 64 64 ∧ units m 64 64 * units (m+2) 64 64 + 1 = units (m+1) 64 64 * units (m+1) 64 64) ∧ units 60 64 64 = 4 ∧ units 61 64 64 = 3 ∧ 64 = 2^5 * units 62 64 64 ∧ 64 = 2^6 * units 63 64 64 ∧ units 64 64 64 = 0 ∧ ¬ ∃ n : Nat, 64 = 2^n * units 64 64 64
~~~

现行回译　连续两步后仍余 r 种时，(r＋1)² 比 (r＋2)r 多一，故第二步前后所余数目的比大于第一步的比。第六十到六十三步依次剩四种、三种、两种、一种。末两步所余份额的倒数恰为二的五次方、六次方。第六十四步剩零，乘二的任何自然数次幂也得不到六十四。

**[Read.Carnap.linked](systems/parallel/Carnap.md#linked)**

~~~text
∀ {I : Type} (on yes : I → Prop), (∃ d : Prop, Trial on yes d) ↔ ∀ i j, on i → on j → (yes i ↔ yes j)
~~~

所读回译　给每种满足条件的试验找同一个二值判定，恰好需要这些试验的结果两两等值。

T03-051　一致　判定 d 在试验变量之外一次选定，要求对所有合条件试验都等值于其结果，故恰对应这些结果两两同值。

T12-092　一致　先选同一个判定，要求它与每次合格试验的结果等值。能够如此选取的充要条件正是所有合格结果两两等值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {I V : Type}, Nonempty V → ∀ (run : I → Prop) (reading : I → V), ((∃ a, Gauges run reading a) ↔ ∀ i j, run i → run j → reading i = reading j) ∧ ((∃ i, run i) → ∀ a b, Gauges run reading a → Gauges run reading b → a = b)
~~~

现行回译　给定非空的量值范围。所有实际满足试验条件的方法都能用同一个电流值来解释，当且仅当这些方法换算出的读数两两相等。只要已有一项适用，这个值就至多有一个。

**[Read.Carnap.moreSpace](systems/parallel/Carnap.md#morespace)**

~~~text
∃ s p : Nat, 3 ≤ p ∧ s + 1 = p + 1 ∧ 3 < s
~~~

所读回译　固定一个时间维，存在大于三的空间维数 s 和至少为三的最大自由类维数 p，满足 s＋1＝p＋1。

T01-064　一致　两个维数取自然数，空间维严格大于三，另一维数至少为三，两边各加一后相等。

T09-030　一致　两个维数都由存在量词引入，空间维数严格大于三，另一维数至少为三，等式两边各添同一个时间维。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (free : Nat → Prop) (g p space k : Nat), free g → 3 ≤ g → LargestFree free p → space+1 = p+k → (k = 1 → 3 ≤ space) ∧ (space ≤ 3 → k ≤ 1)
~~~

现行回译　在同一自由类和最大维数条件下，总维数为 s＋1，s 是空间维数。若决定度为一，s 至少为三。若 s 至多为三，决定度至多为一。

**[Read.Carnap.nested](systems/parallel/Carnap.md#nested)**

~~~text
∀ a b : Nat, a ≤ b → (window b).1 ≤ (window a).1 ∧ (window a).2 ≤ (window b).2 ∧ (window a).2 - (window a).1 = (a : Int)
~~~

所读回译　按书中围绕七十度的择一规则，较窄区间落在较宽区间之内，端点差等于给定宽度。

T04-076　一致　宽度增大时左端点不会右移，右端点不会左移。七十度两侧分配的整数偏移量加起来恰为给定宽度。

T10-065　一致　围绕七十扩大宽度，左端只会向左或不变，右端只会向右或不变。两端采用互补的取整方式，差恰为给定宽度。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (u v : Nat), u ≤ v → ((window u).2 - (window u).1 = (u : Int) ∧ (window v).1 ≤ (window u).1 ∧ (window u).2 ≤ (window v).2 ∧ ((0 ≤ (window v).1 ∧ (window v).2 ≤ 100) ↔ v ≤ 60))
~~~

现行回译　若 u 不大于 v，由约定算出的第一个区间端点差为 u，左端不低于第二个，右端不越过第二个。第二个区间两端都在零到一百度内，恰在 v 不超过六十度时。

**[Read.Carnap.outsideTest](systems/parallel/Carnap.md#outsidetest)**

~~~text
∀ {A : Type} (C : (A → Prop) → Prop) (K : A → Prop), (∀ u, ¬ K u → ∃ d, C d ∧ (∀ z, K z → d z) ∧ ¬ d u) ↔ ∀ u, K u ↔ Envelope C K u
~~~

所读回译　逐个排除类外项，恰好要求 K 等于所有包住 K 的圈的交。

T01-068　一致　每个类外项都可被某个包住 K 的圈排除，所用的圈可各异，这正好使所有这些圈的交不多出任何项。

T09-065　一致　每个类外项可各选一个包住 K 而排除它的圈，故所有这类圈的交不多含任何项，反向也由交的定义得到。

现行回译　按这条规定，每个类外项都落在某一个包住 k 的圈以外。反过来，若包住 k 的圈的交就是 k，也能给每个类外项找到这样的圈。

**[Read.Carnap.pairOfChoices](systems/parallel/Carnap.md#pairofchoices)**

~~~text
∀ k : Nat, (70+(k:Int)+1)-(70-k) = (70+k)-(70-k-1) ∧ (70-k-1 : Int) < 70-k ∧ (70+k : Int) < 70+k+1
~~~

所读回译　右边多一度与左边多一度，宽度相同，两端却都错开了，彼此都未包住对方。

T06-047　一致　把一度分别加在右端或左端，两段同宽。一个左端更靠左，另一个右端更靠右，故互不包含。

T07-046　一致　两区间宽度都是 2k 加一。向左扩的一段下端更低，向右扩的一段上端更高，故两边均有对方未含的点。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {V : Type} (t : Temperature V) (w : Nat), 0 < w → ((∀ l, best t (w:Int) l ↔ l = (window w).1 ∨ (w%2 = 1 ∧ l = (window w).1-1)) ∧ (w%2 = 1 → t.mass (window w).1 (window w).2 = t.mass ((window w).1-1) ((window w).2-1)))
~~~

现行回译　固定正整数宽度。端点取整度数，能取得最大概率的，恰是表二约定取的区间，另在宽度为奇数时还可以把两端都减一度。后一种情形下两区间概率相等。

**[Read.Carnap.pendulum](systems/parallel/Carnap.md#pendulum)**

~~~text
∀ b e : Nat, 20*b = 6300 → b = 315 ∧ ((b ≤ 314 + e ∧ 314 ≤ b + e) ↔ 1 ≤ e)
~~~

所读回译　以百分之一秒计时，记录给出 315。若容差含端点，相对于 314 的比较通过恰在容差至少为 1 时。

T04-074　一致　记录中的二十倍等式确定读数为三百一十五。与三百一十四相差一，两向含等号的容差比较恰在容差至少为一时通过。

T09-048　一致　记录等式除以20得315。容差同时约束两个方向，315与314相差一，取等号也通过，故最小容差为一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (elapsed observed predicted : Nat), atClock 5 38 7 = atClock 5 37 4 + elapsed → 20*observed = 100*elapsed → predicted = 314 → elapsed = 63 ∧ observed = 315 ∧ observed = predicted + 1 ∧ 100*elapsed = 20*predicted + 20
~~~

现行回译　两次读数相隔六十三秒。每周期按百分之一秒计为 315，比文中算得的 314 多一个单位，二十个周期合计多五分之一秒。

**[Read.Carnap.project](systems/parallel/Carnap.md#project)**

~~~text
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, Ramsey theory b → q b
~~~

所读回译　仅依赖观察解释的结论在每个理论模型中成立，等价于它在每个能扩充成理论模型的观察解释中成立。

T06-038　一致　结论仅以观察解释为参数。把理论解释改作存在量化，就得到只对可扩充的观察解释要求该结论。

T12-043　一致　Ramsey 条件只要求观察解释有一种理论扩充。结论不含扩充参数，故可把遍历理论模型改写成遍历可扩充的观察解释。

现行回译　一句话的真假若只取决于观察解释，则从 TC 推出这句话，恰好等于从拉姆齐句 R 推出它。由 R 出发可取一组满足 TC 的解释。反向则用当前满足 TC 的整组解释来见证 R。

**[Read.Carnap.pull](systems/parallel/Carnap.md#pull)**

~~~text
∀ k : Nat, let r := binaryForecast 10 2 k; 0 < r.2 ∧ (5*r.1 > r.2 ↔ 0 < k) ∧ 2*r.1 < r.2
~~~

所读回译　样本十取二，两个基本格中占一个的性质，预测值分母为正。值严格大于五分之一恰在权重大于零时，始终小于二分之一。

T06-063　一致　预测值为 (4+k)/(2(10+k))，分母恒正。超过五分之一等价于 k 为正，严格低于一半则不要求 k 为正。

T10-100　一致　分子为 4＋k，分母为 2×（10＋k），恒正。五倍分子超过分母恰须 k 为正，两倍分子则始终小于分母。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (K w s m a b n d : Nat), 0 < K → 0 < s → 0 < b → weighted K w s m a b = (n,d) → (0 < d ∧ (m*d < s*n ↔ m*K < s*w ∧ 0 < a) ∧ (s*n < m*d ↔ s*w < m*K ∧ 0 < a) ∧ (K*n < w*d ↔ m*K < s*w) ∧ (w*d < K*n ↔ s*w < m*K))
~~~

现行回译　样本非空，取有限非负有理权重 λ＝a/b，式 (9–8) 所得 n/d 有正分母。若 m/s 与 w/K 不等，取正权重，结果严格居于两者之间。权重为零就回到样本比例。两项原已相等，结果也等于这个数。

**[Read.Carnap.rebuild](systems/parallel/Carnap.md#rebuild)**

~~~text
∀ {B F : Type} (S : B → F → Prop) (b : B) (f : F), (Ramsey S b ∧ Bridge S b f) ↔ S b f
~~~

所读回译　存在某种合适扩充，且一旦有这种扩充当前解释就满足理论。这两项合起来等价于当前解释满足理论。

T01-069　一致　第一项只要求存在一个合适扩充，第二项据此推出当前解释也合适，反过来当前解释本身可作扩充见证。

T08-082　一致　Ramsey 要求存在合适扩充，Bridge 从该存在推出当前满足。反向用当前解释本身就能见证存在。

现行回译　在每一份观察解释和理论解释下，R 与条件句 R → TC 合取，恰与 TC 同真同假。正向用条件句，反向由当前解释给出合格的一组。

**[Read.Carnap.responses](systems/parallel/Carnap.md#responses)**

~~~text
∀ u v good₁ good₂ : Prop, (u ↔ v) → (good₁ → u) → (good₂ → ¬ v) → ¬ (good₁ ∧ good₂)
~~~

所读回译　若两项所信同进退，第一次应答若可靠便信前者，第二次若可靠便不信后者，两次不能都可靠。

T05-093　一致　两次都可靠将得到前项为真、后项为假，这与两项等价冲突，故两次可靠不可兼得。

T09-088　一致　若两次都可靠，就同时得到前项为真和后项为假，与两项等价矛盾。末项只排除两次同时可靠。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X S : Type} (syn : S → S → Prop) (believes yes no indicates : X → S → Prop), (∀ s t, syn s t → ∀ x, believes x s ↔ believes x t) → (∀ x s, yes x s → indicates x s → believes x s) → (∀ x s, no x s → indicates x s → ¬ believes x s) → ∀ (d e : S), syn d e → (∀ x, believes x d → believes x e) ∧ (∀ x, yes x d → no x e → ¬ indicates x d ∨ ¬ indicates x e)
~~~

现行回译　若按同义替换规则，凡相信 D 的也都相信 D′，这就给出 (iv)。若肯定答复足以判明相信 D，否定答复又足以判明不信 D′，会相互抵触。故这两次应答至少有一次不能这样表明所信。

**[Read.Carnap.rod](systems/parallel/Carnap.md#rod)**

~~~text
∀ (S F : Prop) (a b l r k : Int), expansion S a b l r k → (S → F → k = 12) → S → F → a = 300 → b = 350 → l = 10000 → r-l = 6
~~~

所读回译　在这次测量上代入线性热胀律和铁的系数，初长一万毫米、温标从三百到三百五十，增长六毫米。

T01-049　一致　在固体与铁的前提下，系数取百万分之十二。温差五十乘初长一万再乘该系数，增长恰为六。

T11-063　一致　固体铁条件给出系数十二，温差五十、初长一万，热胀等式化为末长比初长多六。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (solid iron : X → Prop) (temp len : X → Nat → Int) (k : X → Int), expansion solid temp len k 0 600 → (∀ x, solid x → iron x → k x = 12) → ∀ (c : X), solid c → iron c → temp c 0 = 300 → temp c 600 = 350 → len c 0 = 10000 → k c = 12 ∧ len c 600 - len c 0 = 6
~~~

现行回译　以毫米计，初长一万，时刻零到六百秒，绝对温度由三百升到三百五十。铁棒的膨胀系数是百万分之十二，六百秒时比原长多六毫米，即零点六厘米。

**[Read.Carnap.room](systems/parallel/Carnap.md#room)**

~~~text
∃ f g : (Bool → Prop) → Bool, Selects f ∧ Selects g ∧ f (fun _ => True) ≠ g (fun _ => True) ∧ ∀ b, f (fun x => x = b) = g (fun x => x = b)
~~~

所读回译　两函数各在同一外延上选同一代表。它们在各单项集上一致，对两个全合格的情形却选得不同。

T06-025　一致　每个选择函数都须从非空外延中取代表且只依外延选取，二者在单项集上相同，在全集上选取不同。

T09-074　一致　两选择函数各自尊重外延且有合格者时选合格者，所以单项集取值相同。两个对象都合格时两者所取却相异。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (n : Nat), (∃ eps : (Nat → Prop) → Nat, Selects eps ∧ eps oneTwoThree = n) ↔ n = 1 ∨ n = 2 ∨ n = 3
~~~

现行回译　一个自然数能在某种满足两项公理的解释中成为该外延的代表，当且仅当它等于一、二、三中的一个。正向用第一公理，反向把待取的数放在上条构造中优先的位置。

**[Read.Carnap.rounding](systems/parallel/Carnap.md#rounding)**

~~~text
∀ u a b c d : Nat, 0 < u → 39827*u ≤ a ∧ a ≤ 39828*u → 119087*u ≤ b ∧ b ≤ 119088*u → 10233*u ≤ c ∧ c ≤ 10234*u → 52040*u ≤ d ∧ d ≤ 52041*u → c < a ∧ a < d ∧ d < b ∧ 5*b > 3*d
~~~

所读回译　在共同单位下把四项质量分别夹在指定的两个整数倍之间，则第三小于第一、第一小于第四、第四小于第二，第二的每度平均也超过第四。

T03-047　一致　共同正单位下，四个区间给出 c\<a\<d\<b。末式 5b\>3d 等价于按各自度数比较均值 b/3\>d/5。

T12-089　一致　按同一正单位比较四组上下界，次序为第三、第一、第四、第二。第二除以三大于第四除以五，交叉相乘就是末项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (u a b c d e : Nat), 0 < u → (39827*u ≤ a ∧ a ≤ 39828*u) → (119087*u ≤ b ∧ b ≤ 119088*u) → (10233*u ≤ c ∧ c ≤ 10234*u) → (52040*u ≤ d ∧ d ≤ 52041*u) → (483783*u ≤ e ∧ e ≤ 483784*u) → c < a ∧ a < d ∧ d < b ∧ 3*c < b ∧ d < 5*a ∧ 3*d < 5*b ∧ 2*e < 1000000*u
~~~

现行回译　令 a 到 d 依次对应表一四项，e 对应表二的 64–77。取共同分母为一百万乘 u 的有理近似。在列出的范围内恒有 c＜a＜d＜b，第三项的每度平均低于第二项，第四项的每度平均低于第一、第二项，表二第一行所取整度区间的概率低于一半。

**[Read.Carnap.selected](systems/parallel/Carnap.md#selected)**

~~~text
∀ {O T : Type} (C : O → T → Prop) (e : (T → Prop) → T), Selects e → ∀ o, Ramsey C o ↔ C o (e (C o))
~~~

所读回译　设选择规则在有合格项时必选合格项，且对外延相同的条件选同一项。对任一观察解释，有满足理论和对应规则的整组量，当且仅当按这条规则选出的代表满足整套条件。

T05-095　一致　选择规则兼有非空取成员及同外延同取值，整组量存在恰对应选出的代表满足同一观察下的条件。

T10-006　一致　选择规则同时要求非空时选中成员、同外延时选择相同。每个观察解释下，存在见证与选出的代表合格等价。

现行回译　给定观察解释，拉姆齐句说有整组对象满足 TC。这等价于按 ε 定义的那一组满足 TC。正向用第一公理，反向取该代表作见证。

**[Read.Carnap.smallerSide](systems/parallel/Carnap.md#smallerside)**

~~~text
∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > b ∧ ¬ (2*n ≥ a)
~~~

所读回译　有正的交集数，小于两圈各自的大小，超过小圈一半，又不到大圈一半。

T03-077　一致　交集数 n 为正且小于小圈 b，另有 b\<a。二倍交集数严格大于 b 又严格小于 a，两个半数界都不取等号。

T08-079　一致　交集数 n 为正且小于 b 与 a，二倍 n 严格介于较小圈 b 和较大圈 a 的大小之间。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (c a b : Nat), (0 < c ∧ c < a ∧ c < b) → (((2*c ≥ a ∨ 2*c ≥ b) ↔ 2*c ≥ min a b) ∧ (((2*c ≥ a ∨ 2*c ≥ b) ∧ (2*c ≥ a → c = a)) ↔ b ≤ 2*c ∧ 2*c < a) ∧ (((2*c > a → c = a) ∧ ¬ (2*c ≥ a → c = a)) ↔ 2*c = a))
~~~

现行回译　两圈各有 a、b 项，共 c 项。若共有项和两块余部都非空，达到分割比例就等于 c 至少有较小圈的一半。以 a 圈为候选，既要分割又符合释文第一条在 b 圈上的要求，恰在 c 达到 b 的一半而不到 a 的一半时。构造式允许而释文不允许的临界情形正是 c 等于 a 的一半。

**[Read.Carnap.stronger](systems/parallel/Carnap.md#stronger)**

~~~text
∀ {W : Type} (p q : W → Prop), (∀ w, p w → q w) ↔ ∀ w, excludes q w → excludes p w
~~~

所读回译　甲蕴涵乙，当且仅当乙所排除的状态甲也都排除。

T05-025　一致　展开排除即否定，从甲到乙的蕴涵恰对应从排除乙到排除甲，状态保持相同。

T10-084　一致　排除即命题在该处不成立。甲蕴涵乙与乙不成立就推出甲不成立互为逆否，中文保留了两者的等价关系。

现行回译　i 蕴涵 j，当且仅当 j 所排除的每种状态也都被 i 排除。因此 i 的内容包含 j 的内容。

**[Read.Carnap.switchLaw](systems/parallel/Carnap.md#switchlaw)**

~~~text
∀ {S : Type} (A L E : S → Prop) (R : S → S → S → Prop) (p : S), Derivable A (fun s => E s ∨ L s) R p ↔ Derivable (fun s => A s ∨ L s) E R p
~~~

所读回译　固定数学原句、物理定律、测量记录和规则，物理定律作前提或作原句，能推到同样的句子。

T05-043　一致　两边只把定律从记录一侧移到原句一侧，规则照旧，对任意结论可推导性双向一致。

T09-021　一致　左侧把定律并入记录作前提，右侧并入原句。两类起点都可直接用，推导规则与待推句保持相同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S : Type} (math law data : S → Prop) (r : List S → S → Prop) (q : S), Derivable math (fun s => data s ∨ law s) r q ↔ Derivable (fun s => math s ∨ law s) data r q
~~~

现行回译　保持数学初始句、定律、报告和直接推理规则不变。无论把定律放在前提中还是初始句中，求闭包时都从同一批句子起步，所以能推出同样的结论。

**[Read.Carnap.tableFive](systems/parallel/Carnap.md#tablefive)**

~~~text
∀ m : Nat, 2 ≤ m ∧ m ≤ 64 → m - (m-1) = 1 ∧ m ≠ 1 ∧ 64 - m < 64 - (m-1)
~~~

所读回译　从第二步到第六十四步，以六十四为共同分母，新增分子一，累计分子 m 已不同于一，还剩的状态越来越少。

T06-088　一致　步数含二和六十四两端。相邻累计量之差恒为一，当前累计量不等于一，六十四扣去累计量后严格减少。

T07-014　一致　从二至六十四的每个 m 都比前一分子多一，自身不等于一，而六十四扣去累计数所得严格减少。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (m : Nat), (1 ≤ m ∧ m ≤ 64) → (units 0 m 64 = m ∧ units (m-1) m 64 = 1 ∧ units m 64 64 = 64-m ∧ (units 0 m 64 = units (m-1) m 64 ↔ m = 1))
~~~

现行回译　第一步到第六十四步，把状态按排除顺序逐项计数。第 m 步累计排除 m 个，本步排除一个，仍有 64－m 个。两项排除数只有在第一步相等。

**[Read.Carnap.vague](systems/parallel/Carnap.md#vague)**

~~~text
∀ {X : Type} (Y N : X → Prop), (∀ x, Y x → ¬ N x) → ((∀ x, N x ↔ ¬ Y x) ↔ ¬ ∃ x, ¬ Y x ∧ ¬ N x)
~~~

所读回译　两种反应互斥时，否定区等于肯定区的补集，当且仅当不存在两种反应都没有的样例。

T01-008　一致　互斥已排除同有，再排除同无，就恰好使否定反应逐点等于没有肯定反应。

T09-093　一致　互斥已保证否定反应落在肯定区之外。不存在两种反应都缺的情形，恰好补足肯定区之外都是否定反应这一方向。

现行回译　若两种反应倾向互斥，愿意否定的范围恰是不愿肯定的范围，当且仅当没有一种事例会同时落在两种倾向之外。

**[Read.Carnap.weather](systems/parallel/Carnap.md#weather)**

~~~text
72-69 < 89-84 ∧ (5 : Nat) < 12 ∧ 71-70 = 87-86 ∧ (1 : Nat) < 4 ∧ (4 : Nat) < 5
~~~

所读回译　第二个区间比第四个窄而当前概率更高。第一、第三同宽，第一概率较高，却略低于第四。

T06-062　一致　第二、四区间宽三和五，权重十二高于五。第一、三均宽一，权重四高于一，又低于第四的五。

T08-096　一致　第二与第四的宽度为三和五，概率数为十二和五。第一、第三宽度都是一，概率数四高于一又低于五。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
(width h₂ < width h₄ ∧ h₂.percent > h₄.percent) ∧ (width h₁ = width h₃ ∧ h₁.percent > h₃.percent) ∧ (width h₃ < width h₂ ∧ h₃.percent * width h₂ < h₂.percent * width h₃) ∧ (h₁.percent < h₄.percent ∧ h₄.percent * width h₁ < h₁.percent * width h₄)
~~~

现行回译　h₂ 比 h₄ 窄且概率较高。h₁ 与 h₃ 同宽，前者概率更高。按内容度量会在 h₂、h₃ 中取 h₃，按概率会在 h₁、h₄ 中取 h₄，这两次所取区间内的平均概率密度都较低。

**[Read.Carnap.withoutFive](systems/parallel/Carnap.md#withoutfive)**

~~~text
∃ l r : Int, 0 < l ∧ expansion True 300 350 l r 12 ∧ r-l ≠ 6
~~~

所读回译　初长可改为二万毫米，末长二万零十二毫米，同温差、同系数，满足该律而增量不同。

T02-066　一致　取二万和二万零十二作存在见证，温差五十、系数十二时恰合膨胀式，初长为正且增量十二不等于六。

T12-011　一致　初长二万乘以温差五十和系数十二，再除以一百万，增量为十二，确是正初长而增量异于六的实例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (solid iron : X → Prop) (temp len : X → Nat → Int) (k : X → Int), expansion solid temp len k 0 600 → (∀ x, solid x → iron x → k x = 12) → ∀ (c : X), solid c → iron c → temp c 0 = 300 → temp c 600 = 350 → (len c 600 - len c 0 = 6 ↔ len c 0 = 10000)
~~~

现行回译　照第九、十一行保留固态、铁和两次温度读数，伸长六毫米恰好等于要求初长一万毫米。由初长求增量用上一条推导，反向从同一个热胀式解回初长。

**[Read.Descartes.allies](systems/parallel/Descartes.md#allies)**

~~~text
∃ L R O K : Bool → Prop, (∀ i, L i) ∧ (∀ i, ¬ R i → O i) ∧ (∀ i, R i → ¬ O i) ∧ (∃ i, L i ∧ O i) ∧ (∃ i, R i ∧ K i)
~~~

所读回译　两次守约都有损。无毁灭危险时仍负义务，若会毁灭则免责。前者可以有损仍负约，后者仍可实际践约。

T06-066　一致　两例均有损且有无危险决定免责与否，有损仍负约的例子必无危险，另一例同时有危险且实际履约。

T07-036　一致　两处都有损。负义务的一处由危险时免责可知无危险，另一处兼有危险与实际践约，正好分属两种情形。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (E L R O : T → Prop), (∀ t, E t → L t) → (∀ t, ¬ R t → O t) → (∀ t, R t → ¬ O t) → (∀ t, E t → ¬ R t → L t ∧ O t) ∧ (∀ t, R t → ¬ O t)
~~~

现行回译　若守信的名声只在履约有损时才能取得，对盟友的诺言除会导致彻底覆亡外均须履行，彻底覆亡时则免责，那么在赢得这份名声而履约不致覆亡的场合，君主既有损失又仍负有义务。覆亡时的免责条款一并保留。

**[Read.Descartes.attention](systems/parallel/Descartes.md#attention)**

~~~text
∃ K P A : Bool → Prop, (∀ x, K x → P x ∨ A x) ∧ (∃ x, K x ∧ ¬ P x) ∧ (∃ x, A x ∧ ¬ K x)
~~~

所读回译　记住须有激情或专注这一条件，容许有人专注而未记住，也容许记住而未动情。

T04-038　一致　激情或专注是记住的必要条件。两个见证可在同一解释中分别满足记住而无激情、专注而未记住。

T11-015　一致　记住要求激情或专注，两个见证分别是记住而无激情、专注却未记住，方向都相符。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (K P A R W : T → Prop), (∀ t, K t → P t ∨ A t) → (∀ t, R t → P t → W t) → ∀ t, K t → R t → W t ∨ A t
~~~

现行回译　要记得新遇之物，印象须由激情或专注加强。对象若只显得罕见，此处起作用的激情便是惊奇。因此，凡只显得罕见又被记住的事物，其印象都经过惊奇或专注的加强。

**[Read.Descartes.illness](systems/parallel/Descartes.md#illness)**

~~~text
∃ R F S : Bool → Prop, (∀ t, F t → R t) ∧ (∀ t, F t → S t) ∧ F true ∧ ¬ R false ∧ ¬ S false ∧ ¬ (∀ t, F t)
~~~

所读回译　可有两个场合，遵行准则以能推理为条件，遵行又足以有满足。一处确实遵行，另一处既不能推理也没有这种满足，因而并非处处遵行。

T01-036　一致　遵行分别推出能推理和有满足，故一处遵行而另一处两条件都缺时，全称遵行必然失败。

T07-038　一致　两条蕴涵的前件都是遵行，故能推理是必要条件，满足是遵行的后果。第二场合两者都没有，确实未遵行。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (I R S : T → Prop), (∀ t, S t → R t) → (∃ t, I t ∧ ¬ R t) → ∃ t, I t ∧ ¬ R t ∧ ¬ S t
~~~

现行回译　若享有合理满足的能力以能推理为条件，又有患病时完全不能推理的情形，则就在这样的病况中，推理和享有合理满足的能力都已丧失。

**[Read.Descartes.lostTraveller](systems/parallel/Descartes.md#losttraveller)**

~~~text
∃ r : Nat → Bool, (∀ t, r (t+1) = r t) ∧ (∃ e : Bool, r 0 = e) ∧ (∃ e : Bool, r 0 ≠ e)
~~~

所读回译　有一条始终不换方向的路线，给它配上一个目标方向可以相合，配上另一个则不合。

T05-010　一致　相邻时刻方向都相同，起点方向与其反向可分别充当相合及不合的目标。

T11-092　一致　相邻时刻方向相同使全程方向固定。初始方向既可配同向目标，也能配到不同方向的目标。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (d : Nat → D) (g : Nat → Prop), (∀ k, ¬ g k → d (k+1) = d k) → ∀ n, (∀ k, k < n → ¬ g k) → d n = d 0
~~~

现行回译　旅人若在每次缺少充分改向理由时沿原方向走，而前 n 步都缺少这种理由，到第 n 步时便仍朝着起初的方向。

**[Read.Descartes.sadAir](systems/parallel/Descartes.md#sadair)**

~~~text
∀ {X : Type} (S P : X → Prop), (∃ x, S x ∧ P x) → ¬ (∀ x, S x → ¬ P x) ∧ ¬ (∀ x, P x → ¬ S x)
~~~

所读回译　若有一曲兼具两种效果，无论从哪一项出发，普遍排斥另一项的说法都不成立。

T04-079　一致　同一曲子同时满足两种效果，直接给出从第一种排斥第二种、从第二种排斥第一种这两条全称式的反例。

T10-009　一致　同一曲同时具有两种效果，既是从第一种排除第二种的反例，也是反向排除的反例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (C S P : A → Prop), (∃ x, C x ∧ S x ∧ P x) ↔ ∃ x : {a // C a ∧ S a}, P x.val
~~~

现行回译　有曲调可以写成，既悲伤又悦人。用限定了范围的说法来表达，便是可写成的悲伤曲调中有悦人的。两种写法指向同一支曲调。

**[Read.Frege.article](systems/parallel/Frege.md#article)**

~~~text
∀ a b c : Int, Denotes (fun x => x + 3 = 5) a 2 ∧ Denotes (fun x => x*x = 1) b b ∧ Denotes (fun x => x ≠ x) c c
~~~

所读回译　加三得五的唯一整数是二。平方为一有两个解，与自己不同没有解。后两案各交回原本给定的输入。

T06-046　一致　加三得五唯一解二，平方为一有正负一两解，自异无解。后两者均触发无唯一解时原样返回的规则。

T08-063　一致　加三得五唯一确定二。平方为一有正负一两个解，自异没有解，故后两项都按非唯一条款返回原输入。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {O : Type} (course : (Int → Output) → O) (num : Int → O) (theOf : O → O), (∀ (g : Int → Output) (a : Int), onlyAt g a → theOf (course g) = num a) → (∀ (g : Int → Output), (¬∃ (a : Int), onlyAt g a) → theOf (course g) = course g) → theOf (course plusThreeEqFive) = num 2 ∧ theOf (course squareEqOne) = course squareEqOne ∧ theOf (course unlikeItself) = course unlikeItself ∧ theOf (course addThree) = course addThree
~~~

现行回译　加三得五的唯一整数是二。平方等于一至少有一和负一两个解，不同于自身没有解。「加三」处处给数。后面三次所得都是原来的值程。

**[Read.Frege.basePlane](systems/parallel/Frege.md#baseplane)**

~~~text
(radii 0 1 = radii 0 (-1) ∧ (1 : Int) ≠ -1) ∧ ∀ i j r s : Int, radii i j = radii r s → signed i j = signed r s → i = r ∧ j = s
~~~

所读回译　固定原点、横轴单位点。上下两点到两端的平方距离各相同，纵坐标不同。若还保留有向面积的两倍，两个整数坐标都唯一。

T04-040　一致　纵坐标一和负一给出相同的两项平方距离。有向面积的两倍恰是纵坐标，连同两距离相同便可确定两坐标。

T08-011　一致　点 (0,1) 与 (0,−1) 的两项距离平方相同。有向面积的两倍给出纵坐标，合用即可定点。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P L : Type} (mirror : L → P → P), (∀ (l : L) (x : P), mirror l (mirror l x) = x) → (∀ (x y : P), ∃ (l : L), onAxis mirror x l ∧ onAxis mirror y l) → ∀ (o a c d : P) (i j m : L), atCrossing mirror o i j → onAxis mirror a i → ¬onAxis mirror a j → atCrossing mirror c i m → atCrossing mirror d j m → o ≠ c → (∀ (b : P), onAxis mirror b j → ¬onAxis mirror b i → ratioAt mirror o a b o c d) ∧ ((∃ (b : P), ∃ (b' : P), onAxis mirror b j ∧ ¬onAxis mirror b i ∧ onAxis mirror b' j ∧ ¬onAxis mirror b' i ∧ b ≠ b') → ¬∀ (b b' : P), ratioAt mirror o a b o c d → ratioAt mirror o a b' o c d → b = b')
~~~

现行回译　A 在第一条线上而不在第二条线上。若容许上述重合，第二条线上凡不在第一条线上的 B，都能按图使 OAB 同 OCD 相似，从而对应 OC∶OD。只要有两个这样的 B，F.10 所说的唯一性就不能成立。

**[Read.Frege.being](systems/parallel/Frege.md#being)**

~~~text
∀ {T : Type} (b : T → Prop), ((∀ p : T → Prop, (∃ z, p z) ↔ ∃ z, b z ∧ p z) ↔ ∀ z, b z) ∧ (∀ p : T → Prop, (∃ z, p z) ↔ ∃ z, z = z ∧ p z)
~~~

所读回译　对每一个条件，若有满足者等价于有满足它又具备某种存在性质的对象，此性质就须遍及全域，反之亦然。以自同一作附加项永远不改变结果。

T03-046　一致　附加性质在任意谓词的存在判断中都可略去，恰须它处处成立。自同一在每点成立，符合这一条件。

T10-054　一致　将所有条件都不受附加限制影响作为判据，恰要求附加性质遍及全域。每个对象与自身同一，故第二项总成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (hasBeing : A → Prop), ((∀ (f : A → Prop), (∃ (x : A), f x) ↔ ∃ (x : A), hasBeing x ∧ f x) ↔ ∀ (x : A), hasBeing x) ∧ ((∃ (x : A), ¬hasBeing x) → ¬((∃ (x : A), ¬hasBeing x) ↔ ∃ (x : A), hasBeing x ∧ ¬hasBeing x))
~~~

现行回译　改读对任一概念都保持原来存在判断的真假，当且仅当每个对象都具有附加的规定。若有对象不具备它，改读后的话要求有对象既具备又不具备它。

**[Read.Frege.berlin](systems/parallel/Frege.md#berlin)**

~~~text
∀ b r g : Prop, (¬b → ¬g) → (r → ¬g) → (¬b → ¬g) ∧ (r → ¬g) ∧ (¬b ∨ r → ¬g)
~~~

所读回译　若不在柏林就未犯这桩谋杀，若在罗马也未犯，则分别给出否定的、肯定的小前提都能以同一规则得结论。只知道两者至少一项成立也够。

T06-076　一致　两条规则分别以不在柏林和在罗马为前提，结论都是未犯案。末项把两前提合成析取，任一成立即可。

T11-043　一致　不在柏林和在罗马分别都能推出未犯案，末项再以两前提的析取推出同一结论。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (inBerlin inRome guilty : Prop), ((¬inBerlin → ¬guilty) ∧ ¬inBerlin → ¬guilty) ∧ ((inRome → ¬guilty) ∧ inRome → ¬guilty)
~~~

现行回译　在每一段里，断定条件句，又断定它的前件，便能推出被告没有犯这件谋杀案。两次应用同一个推理规则，前一次拿否定的思想作前件。

**[Read.Frege.bound](systems/parallel/Frege.md#bound)**

~~~text
∀ {X : Type} (e : (X → Prop) → X), revised e → ∀ x y : X, ¬ x ≠ y
~~~

所读回译　若全部概念的外延满足所写的双向判准，就不能有任意两个可区分的对象。

T01-060　一致　双向判准遍及所有概念对，结论逐对否定对象不相等，因而没有可区分的两个对象。

T08-037　一致　revised 的双向判准只在两外延自身以外检验概念是否相符。结论对任意两对象都否定它们相异。

现行回译　若有这样的外延指派，论域里便找不到两个不同对象。

**[Read.Frege.cato](systems/parallel/Frege.md#cato)**

~~~text
∃ S : Nat → Nat → Prop, S 0 0 ∧ (∃ a, S a 0 ∧ ¬ S 0 a ∧ ¬ S a a) ∧ ∃ b, S 0 b ∧ ¬ S b 0 ∧ ¬ S b b
~~~

所读回译　某个二元关系在原来两处都填零时成立。还有两个试值，各使一种单换成立、另一种单换和同换失败。

T03-019　一致　关系在 (0,0) 处成立。用 a 只换首位成功，用 b 只换末位成功，反向单换及各自同换均失败。

T11-096　一致　在零零成立之外，一试值只换首位成功，另一只换末位成功。两者各自同换两位都失败。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A T : Type} (verb : A → A → T) (c : A), (subjectGap c ≠ objectGap c ∧ subjectGap c ≠ bothGaps A ∧ objectGap c ≠ bothGaps A) ∧ (∀ (x : A), fill verb (subjectGap c) x = verb x c ∧ fill verb (objectGap c) x = verb c x ∧ fill verb (bothGaps A) x = verb x x) ∧ fill verb (subjectGap c) c = verb c c ∧ fill verb (objectGap c) c = verb c c ∧ fill verb (bothGaps A) c = verb c c
~~~

现行回译　三种空位安排两两有别。填 x 依次得到 R(x,c)、R(c,x)、R(x,x)。以加图 c 自己填入，三次都还原 R(c,c)。

**[Read.Frege.collision](systems/parallel/Frege.md#collision)**

~~~text
∀ {D : Type} (e : (D → Prop) → D), ¬ ∀ F G, e F = e G → ∀ a, F a ↔ G a
~~~

所读回译　若给域上所有谓词在同域内各派一个外延，无法保证外延相同的两谓词在每点都符合。

T03-055　一致　任给同域内的外延分派，所否定的都是同外延必处处同判这一全称保证，范围涵盖所有谓词。

T12-071　一致　外延指派接受域上任意谓词且取值仍在原域。否定所及是对所有谓词对从外延相同推出逐点等值的保证。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (ext : (A → Prop) → A), ¬∀ (P Q : A → Prop), ext P = ext Q → ∀ (x : A), P x → Q x
~~~

现行回译　若给全部谓词在原来的对象域里各取一个外延，从外延相同到第一个概念的每个实例也是第二个概念的实例，这一步不可能通行。

**[Read.Frege.copernicus](systems/parallel/Frege.md#copernicus)**

~~~text
∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ V p → V q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q
~~~

所读回译　若人相信这两项，一项假一项真，则相信既不一律担保真也不一律担保假，两项有别。

T04-083　一致　所信两项中，一假反驳所信皆真，一真反驳所信皆假。同一真假谓词给出相反结果也保证两项不同。

T10-002　一致　所信的 p 为假，q 为真，分别反驳了所信必真与所信必假，真假相反也排除了 p 与 q 同一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {C T : Type} (thought : C → T) (believes trueOf : T → Prop) (orbits motion : C), reported thought believes orbits → reported thought believes motion → ¬trueOf (thought orbits) → trueOf (thought motion) → (reported thought believes orbits ↔ reported thought believes motion) ∧ (¬∀ (r : C), reported thought believes r → trueOf (thought r)) ∧ (¬∀ (r : C), reported thought believes r → ¬trueOf (thought r)) ∧ ∀ (r s : C), thought r = thought s → (reported thought believes r ↔ reported thought believes s)
~~~

现行回译　两条报告同真，却既不能从报告真一概推出所信的思想真，也不能一概推出它假。若两个从句表达同一思想，互换它们便保持这类报告的真假。

**[Read.Frege.direction](systems/parallel/Frege.md#direction)**

~~~text
∃ e : (Bool → Prop) → Bool, (∀ p q, (∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x)) → e p = e q) ∧ ¬(∀ p q, e p = e q → ∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x))
~~~

所读回译　有一种二元域指派，例外之外同判总能推出同一外延，同一外延却不能保证在其余点同判。

T01-001　一致　同一指派排除两外延点后，同判足以推出外延相等，反向全称式则被否定。

T10-034　一致　例外是两项指派所得的对象。公式肯定在其余点同判足以保证指派相同，同时否定反向的普遍保证。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (P Q : A → Prop) (p q : A), pairLaw P Q p q → ((∀ (x : A), P x ↔ Q x) → p = q) ∧ (p = q → ∀ (x : A), x ≠ p → (P x ↔ Q x)) ∧ (p = q → ∀ (x : A), x ≠ q → (P x ↔ Q x)) ∧ ((∀ (x : A), P x ↔ x = p) → (∀ (x : A), Q x ↔ x = q) → p = q)
~~~

现行回译　处处同判便有同一外延。若外延相同，除去第一个或除去第二个外延，余处都同判。若两个概念各只收自己的外延，印式还会要求两个外延相等。

**[Read.Frege.displaced](systems/parallel/Frege.md#displaced)**

~~~text
∀ {D : Type} (f : D → D), (∀ x y, f x = f y → x = y) → (∀ x, f x ≠ x) → ∀ e : (D → Prop) → D, ¬ ∀ F G, e F = e G → ∀ a, a ≠ e F → (F a ↔ G a)
~~~

所读回译　若有无不动点的单射，则即使准许同外延谓词在其外延处不同，也无法为全部谓词安排这样的同域外延。

T03-058　一致　前提同时要求单射与无不动点。即使逐点相合只查共同外延以外的对象，仍排除了对所有谓词的这种指派。

T07-054　一致　给定无不动点的单射，公式排除所有把谓词送回同域且让同外延谓词在该外延以外处处一致的指派。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (s : A → A), (∀ (a b : A), s a = s b → a = b) → (∀ (a : A), s a ≠ a) → ∀ (ext : (A → Prop) → A), ¬∀ (P Q : A → Prop), ext P = ext Q → ∀ (x : A), x ≠ ext P → P x → Q x
~~~

现行回译　若有这样的单射，且每一谓词在本域中都有外延，即使除去了共同的外延，也不能通行地把第一个概念的其余实例都归入第二个概念。

**[Read.Frege.distances](systems/parallel/Frege.md#distances)**

~~~text
∀ d e a c : Int, ((∃ b, shift d a b ∧ shift e b c) ↔ shift (d+e) a c) ∧ (shift d a c ↔ shift (-d) c a)
~~~

所读回译　从一点先移 d 再移 e 有一个中间点，恰好等于总共移 d 加 e。反向走原路的位移是原来的负数。

T06-016　一致　两次位移经同一中间点相接，与起终点相差 d 加 e 等价。倒换起终点时位移取负。

T11-022　一致　经过同一中间点连续加 d 和 e 等价于一次加两者之和，交换起终点则位移取负。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (R S : A → A → Prop), (∀ (a c : A), converse (follow R S) c a ↔ follow (converse S) (converse R) c a) ∧ (inhabitedRel (follow R S) ↔ ∃ (b : A), (∃ (a : A), R a b) ∧ ∃ (c : A), S b c) ∧ (¬inhabitedRel R → ¬inhabitedRel (converse R) ∧ ¬inhabitedRel (follow R (converse R))) ∧ ((∀ (a c b : A), R a b → R c b → a = c) → ∀ (a c : A), follow R (converse R) a c ↔ a = c ∧ ∃ (b : A), R a b)
~~~

现行回译　逆转合成后的路程，可以倒换次序逐段逆转。合成有实例，恰在有一点既是前一段的终点又是后一段的起点。空关系求逆或同其逆合成仍为空。若终点能确定起点，关系同其逆相接恰在原来能出发的点上给出恒等关系。

**[Read.Frege.divided](systems/parallel/Frege.md#divided)**

~~~text
(∃ f : Fin 24 → Fin 1, ∀ z, ∃ j, f j = z) ∧ ¬(∃ g : Fin 24 → Fin 1, ∀ i j, g i = g j → i = j)
~~~

所读回译　从二十四个卷号到一个诗号有覆盖全部诗号的对应，找不到将不同卷号都保留为不同诗号的对应。

T02-068　一致　每个诗号都可有卷号对应，故能满射。不同卷号必落在同一个诗号上，故不能单射。

T10-001　一致　前项要求唯一的诗号有卷号对应，后项否认能把二十四个卷号彼此区分地映入这个单元素集。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W U : Type} (count : W → U → Nat) (iliad : W) (poem song : U), count iliad poem = 1 → count iliad song = 24 → poem ≠ song ∧ ¬∃ (intrinsic : W → Nat), ∀ (unit : U), count iliad unit = intrinsic iliad
~~~

现行回译　这两种计数所依据的单位有别。只给作品本身配一个数，无法在按诗和按歌计数时都给出应得的数。

**[Read.Frege.emptyRadical](systems/parallel/Frege.md#emptyradical)**

~~~text
(∀ n : Int, (∃ x, x*x = n) → (∀ y, y*y = n → y = n) → n = 0) ∧ ¬(∀ n : Int, (∀ y, y*y = n → y = n) → n = 0)
~~~

所读回译　整数有平方根且每个平方根都等于原数，原数必零。若略去存在条件，对所有整数就不成立。

T03-009　一致　取任一整数根，它和相反数都须等于原数，故原数为零。略去存在前提后，无根的负数就能反驳全称句。

T09-004　一致　有根时正负两根都得等于原数，只能是零。负整数无根，使删去存在条件的版本失效。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {N : Type} (square neg : N → N) (zero : N), (∀ (x : N), ∃ (a : N), square a = x) → (∀ (a : N), square (neg a) = square a) → (∀ (a : N), neg a = a → a = zero) → (∃ (x : N), x ≠ zero) → (∀ (x : N), (∀ (a : N), square a = x → a = x) → x = zero) ∧ ¬∀ (x a : N), (square a = x → a = x) → x = zero
~~~

现行回译　若 x 的每一个平方根都等于 x，根 a 和 −a 便都等于 x，所以 x＝0。若将 a 的全称移到整句外，对任意非零 x 取 a＝x，内层条件式成立，外层结论却不成立。

**[Read.Frege.enlarged](systems/parallel/Frege.md#enlarged)**

~~~text
∃ f : Bool → Option Bool, (∀ x, x = true → ∃ y, f x = some y) ∧ ¬(∀ x, ∃ y, f x = some y)
~~~

所读回译　存在一个在旧输入上总有返回值的运算，加进另一个输入后就不能保证处处有值。

T02-051　一致　旧域只取 true，运算在该处必有返回值。扩至两个输入后不再处处有值，缺值处只能为 false。

T07-070　一致　旧输入 true 一定返回某个值，而全域处处返回被否定。布尔域只多出 false，故无值处只能是它。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} [DecidableEq A] (rep : (A → A) → A → Prop), (∀ (F G : A → A) (u v : A), rep F u → rep G v → (u = v ↔ ∀ (x : A), F x = G x)) → ∀ (t f : A), f ≠ t → rep (equalsOne t f t) t → rep (equalsOne t f f) f → ∀ (F G : A → A) (u v : A), rep F u → rep G v → (u = v ↔ ∀ (x : A), F x = G x) ∧ (u = f ↔ ∀ (x : A), F x = equalsOne t f f x) ∧ (horizontal t f u = t ↔ ∀ (x : A), F x = equalsOne t f t x) ∧ (stroke t f u = t ↔ ¬∀ (x : A), F x = equalsOne t f t x) ∧ (conditional t f u v = t ↔ (∀ (x : A), G x = equalsOne t f t x) → ∀ (x : A), F x = equalsOne t f t x)
~~~

现行回译　两个值程相等归于两函数逐项同值。一个值程等于假，归于它的函数同「等于假」逐项同值。横线、否定及条件式的真，分别归于相应函数与「等于真」逐项同值、并非逐项同值、由下支的同值推出上支的同值。

**[Read.Frege.foliage](systems/parallel/Frege.md#foliage)**

~~~text
∀ {T : Type} (p : T → Int → Prop) (x : T) (d : Int), (p x (indicated d 0) ↔ p x (indicated (d+1) (-1))) ∧ ¬ (∀ q : T → Int → Prop, q x (indicated d 0) ↔ q x (indicated (d+1) 0))
~~~

所读回译　同一棵树在当日的今天与次日的昨天就任何给定性质同判。若两天都说今天，不能对所有性质保证同判。

T01-051　一致　次日减一天仍是当日，故同一对象的性质判定相同。两次都取当天则日期有别，存在能区别它们的性质。

T10-053　一致　同一棵树的两个时间指称都算到 d，故任一性质同判。若次日偏移仍取零，两个日期便可被某一性质区分。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Tree Day Thought : Type} (leafy : Tree → Day → Thought) (trueOf : Thought → Prop) (tree : Tree) (yesterday : Day → Day) (today tomorrow later : Day), yesterday tomorrow = today → trueOf (leafy tree today) → ¬trueOf (leafy tree later) → leafy tree (yesterday tomorrow) = leafy tree today ∧ trueOf (leafy tree (yesterday tomorrow)) ∧ leafy tree (yesterday tomorrow) ≠ leafy tree later
~~~

现行回译　次日的「昨天」指回今天，所重述的还是今天这棵树枝叶青绿的思想。若今天说这话为真，半年后照原样说那时的树却为假，两次所表达的思想就不同。

**[Read.Frege.gothic](systems/parallel/Frege.md#gothic)**

~~~text
(∀ k : Int, (∀ z : Int, z*z = 4 → fourth z = k) → k = 16) ∧ ¬(∀ k z : Int, (z*z = 4 → fourth z = k) → k = 16) ∧ (((3:Int)*3 = 4 → fourth 3 = 17) ∧ (17:Int) ≠ 16)
~~~

所读回译　若四的一切平方根都是某数的四次根，该数须为十六。只让任意一个给定数满足内层条件式就推不出。取三和十七，内层条件式真，结论假。

T04-004　一致　前一式要求所有平方根都满足四次方条件。后一式单取三时内层前件为假，故十七也可通过，却不等于十六。

T08-038　一致　前式对全部平方根共用同一个 k。后式只给一个 z，取三时前件假，故十七通过条件却不等于十六。

现行回译　在整数上，前件若对每个 x 成立，由二就是四的平方根，可知 m 为十六。若把全称移到整个判断外，取三和十七，内层条件式成立，外层结论不成立。

**[Read.Frege.horizontalLaw](systems/parallel/Frege.md#horizontallaw)**

~~~text
∀ t : Item, (horizontal t = t ↔ t = .yes ∨ t = .no) ∧ horizontal (horizontal t) = horizontal t ∧ stroke (stroke t) = horizontal t ∧ stroke (horizontal t) = stroke t ∧ stroke (stroke (.numeral 2)) ≠ .numeral 2
~~~

所读回译　横线恰保持两个真值。重复横线无变化。两次否定等于一次横线。在否定前先加横线也不改变结果。数二经两次否定并不回到二。

T06-074　一致　横线不动点恰为两个真值，重复横线、两次否定、否定前加横线三式均对应，数二还给出双否定未还原的特例。

T12-072　一致　横线只固定两真值且可重复，两次否定等于横线，先加横线不影响否定。数二经两次否定落在否值，确已改变。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} [DecidableEq A] (t f x two : A), f ≠ t → two ≠ t → two ≠ f → (horizontal t f x = x ↔ x = t ∨ x = f) ∧ horizontal t f (horizontal t f x) = horizontal t f x ∧ stroke t f (stroke t f x) = horizontal t f x ∧ stroke t f (horizontal t f x) = stroke t f x ∧ horizontal t f two = f ∧ stroke t f two = t ∧ stroke t f (stroke t f two) ≠ two
~~~

现行回译　横线的值与原对象相等，恰好说明原对象是真或假。再加横线不变，两次否定合为一条横线，否定前的横线也可省去。输入数二依次得假、真，双重否定的值异于二。

**[Read.Frege.imaginary](systems/parallel/Frege.md#imaginary)**

~~~text
(∀ u : Int, (u*u+4 = 3 ↔ u*u+9 = 8) ∧ u*u+4 ≠ 3) ∧ squarePair 0 1 = (-1,0) ∧ squarePair 0 (-1) = (-1,0) ∧ (1 : Int) ≠ -1
~~~

所读回译　固定纵坐标二。两个圆对整数横坐标的条件等价且无解。改按实部、虚部算平方，正负两个虚数单位都给出负一，二者的虚部有别。

T01-025　一致　两个整数条件都化为横坐标平方等于负一。虚部取一或负一、实部为零的两对数平方后同为负一。

T08-056　一致　两个圆的横坐标条件都化为整数平方等于负一。另两对虚部相反，按复数乘法平方同得 (−1,0)。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {R : Type} (s : Components R) (d : R), (∀ (a b : R), onSection s (s.neg (squared s d)) a b ↔ a = s.zero ∧ (b = d ∨ b = s.neg d)) ∧ (∀ (a b : R), onSection s s.zero a b ↔ a = s.zero ∧ b = s.zero) ∧ (∀ (a b : R), onSection s (squared s d) a b ↔ b = s.zero ∧ (a = d ∨ a = s.neg d)) ∧ (d ≠ s.zero → d ≠ s.neg d ∧ ∀ (a : R), ¬onSection s (s.neg (squared s d)) a s.zero)
~~~

现行回译　g 为 −d² 时得 di、−di，为零时只得零，为 d² 时得 d、−d。d 非零时，第一种情形的两个交点不同，且无实交点。保持 g 不变，圆心和半径便可一起变而不移动交点。

**[Read.Frege.jury](systems/parallel/Frege.md#jury)**

~~~text
∀ p q : Bool, (joint p q = false ↔ (p,q) = (false,false) ∨ (p,q) = (true,false) ∨ (p,q) = (false,true)) ∧ (joint p q = true ↔ p = true ∧ q = true)
~~~

所读回译　若合取为假，两件事可皆假或恰一真。合取为真才要求两件事皆真。

T05-039　一致　皆假及恰一真列尽合取为假的三种组合，余下的双真恰是合取为真的唯一组合。

T11-102　一致　假值列出双假和两种单真，真值只对应双真。四种输入已穷尽，中文的两种判断与此相合。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (intentWood intentForest : Prop), (intentWood ∧ ¬intentForest → ¬(intentWood ∧ intentForest)) ∧ (intentWood → (¬(intentWood ∧ intentForest) ↔ ¬intentForest)) ∧ (¬(intentWood ∧ intentForest) ↔ ¬intentWood ∨ ¬intentForest)
~~~

现行回译　故意点火而无意引起林火，就须对整个合取答否。若已经知道故意点火，合取为假恰好表明引起林火并非出于故意。只判整个合取为假，所得是至少有一项不真。

**[Read.Frege.morning](systems/parallel/Frege.md#morning)**

~~~text
∀ {I X : Type} (denote : I → X) (a b : I), denote a = denote b → a ≠ b → (∀ p : X → Prop, p (denote a) ↔ p (denote b)) ∧ ∃ q : I → Prop, q a ∧ ¬ q b
~~~

所读回译　给定不同且同指的两种呈现，一切只查对象的性质对它们所指同判。却有检查呈现的条件只接受其一。

T04-034　一致　同指保证任一对象性质同判，呈现本身却不同，因而可取在第一种呈现上真、第二种上假的条件。

T11-001　一致　同指使任一对象谓词同判，呈现本身相异，故可用只接受第一种呈现的条件区分它们。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S A T : Type} (denote : S → A) (illumination : S → T) (morningName eveningName : S), denote morningName = denote eveningName → ∀ (accept reject : T → Prop), (∀ (t : T), accept t → ¬reject t) → accept (illumination morningName) → reject (illumination eveningName) → (∀ (p : A → Prop), p (denote morningName) ↔ p (denote eveningName)) ∧ illumination morningName ≠ illumination eveningName ∧ ¬∀ (x y : S), denote x = denote y → illumination x = illumination y
~~~

现行回译　只察看对象，任一性质对两名所指的判定都相同。若有上述听者，两句所表达的思想却须有别，同指替换因而不能总保持思想。

**[Read.Frege.movingCode](systems/parallel/Frege.md#movingcode)**

~~~text
∀ {X : Type} (i j : X), i ≠ j → ∀ e : (X → Prop) → X, (∀ p q, (∀ t, p t ↔ q t) → e p = e q) → ¬∀ p q, e p = e q → ∀ t, t ≠ e p → (p t ↔ q t)
~~~

所读回译　有两异物，若逐点同判的概念得到相同对象，就不能保证同一对象所代表的各概念只在该对象上才可能不同。

T03-075　一致　域中有异物且逐点同判保证同一指派。否定项精确针对同指派时除该对象外处处同判的保证。

T11-056　一致　前提由逐点同判推出同一代表。结论否定了同一代表总能保证除代表自身外各处都同判。

现行回译　若处处同判的概念有同一外延，就不能再让同一外延的概念在这个外延之外都同判。

**[Read.Frege.odysseus](systems/parallel/Frege.md#odysseus)**

~~~text
∀ {X : Type} (p : X → Bool) (n : Option X), (evaluate p n = none ↔ n = none) ∧ (evaluate p n = some false ↔ ∃ a, n = some a ∧ p a = false)
~~~

所读回译　对全定义的二值谓词，普通述谓缺值恰在名缺指称时，取假恰在名有所指且该对象不满足谓词时。

T06-021　一致　缺值与名缺指称互推。取假也有双向条件，即名须指称一个具体对象，且谓词在该对象上取假。

T11-094　一致　谓词对所有对象都有二值输出，缺值只源于名无所指。输出假恰要求有指称且谓词在该对象上为假。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A T : Type} (thought : T) (p : A → Prop) (name : Option A), (ordinary thought p name).fst = (ordinary thought p none).fst ∧ ((ordinary thought p name).snd = none ↔ name = none) ∧ ((ordinary thought p name).snd = some True ↔ ∃ (x : A), name = some x ∧ p x) ∧ ((ordinary thought p name).snd = some False ↔ ∃ (x : A), name = some x ∧ ¬p x)
~~~

现行回译　名字有所指与否不改动这里保留的思想。若没有所指，述谓缺少真值。若有，所指满足谓词时句子为真，不满足时句子为假。

**[Read.Frege.oneObject](systems/parallel/Frege.md#oneobject)**

~~~text
∃ f : (Unit → Prop) → Unit, revised f
~~~

所读回译　在只有一个对象的域中，可以给每个概念指派一个外延，使两个概念的外延相同当且仅当它们在各自外延以外的每个对象上同真同假。

T02-012　一致　revised 比较两个概念时同时排除两者的外延对象，余处同真同假与外延相等互为充要条件。

T07-091　一致　修订条件排除两个概念各自的外延后才逐点比较。单元素域中两外延必同，域内也无余下对象，故这种指派存在。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (A : Type), (∃ (e : (A → Prop) → A), revised e) ↔ ∃ (a : A), ∀ (b : A), b = a
~~~

现行回译　能给论域中一切谓词指派符合印式的外延，恰好在这个论域只有一个对象的情形。

**[Read.Frege.powers](systems/parallel/Frege.md#powers)**

~~~text
(∀ t : Int, t*t = 9 → fourth t = 81) ∧ ((1:Int)*1 ≠ 9 ∧ fourth 1 ≠ 81 ∧ (1*1 = (9:Int) → fourth 1 = 81))
~~~

所读回译　每个整数平方若为九，四次方就是八十一。一的平方与四次方都不符，条件式在一上仍成立。

T02-059　一致　整数平方为九便得四次方为八十一。代入一时前后两项各自为假，整个蕴涵仍为真。

T08-005　一致　平方为九保证四次方为八十一。取一时前后件都假，所写蕴涵仍真。

现行回译　在整数中，凡平方是九的数，四次方就是八十一。一的平方不是九，四次方也不是八十一，条件判断在一上仍然成立。

**[Read.Frege.quadrature](systems/parallel/Frege.md#quadrature)**

~~~text
(∃ a b : Prop, (a → b) ∧ a ∧ b) ∧ (∃ a b : Prop, (a → b) ∧ ¬a ∧ ¬b) ∧ (∃ a b : Prop, (a → b) ∧ ¬a ∧ b)
~~~

所读回译　条件式在前后件都真、都假、前假后真三种赋值下分别可成立。

T04-020　一致　三个存在式都要求条件式成立，前后件分别同真、同假、前假后真，恰为中文列出的三种赋值。

T07-088　一致　三个合取项分别另取前后件，在真真、假假、假真三种赋值中各要求蕴涵成立，回译保留了分别存在的意思。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (A B Γ : Prop), (B → A ↔ A ∧ B ∨ A ∧ ¬B ∨ ¬A ∧ ¬B) ∧ (¬(B → A) ↔ ¬A ∧ B) ∧ (¬(Γ → B → A) ↔ (¬A ∧ B) ∧ Γ) ∧ (¬((B → A) → Γ) ↔ ¬Γ ∧ (B → A)) ∧ (B ∧ ¬A ∧ ¬Γ → (B → A) → Γ)
~~~

现行回译　B→A 排除 A 假而 B 真。放在上支，外式排除 A 假而 B、Γ 都真。放在下支，外式排除 Γ 假而 B→A 真。第 7 页末说要排除的 B 真而 A、Γ 都假，反倒使后一式为真。

**[Read.Frege.rectangle](systems/parallel/Frege.md#rectangle)**

~~~text
∀ {D : Type} (P Q : D → Prop), (∀ x, (P x ∧ Q x) ↔ Q x) ↔ (∀ x, Q x → P x)
~~~

所读回译　删去第一个标志后，逐点外延不变，当且仅当第二个标志已蕴涵第一个。

T01-083　一致　从合取删去第一项后只剩第二项。要逐点保持原值，正须每个满足第二项的对象也满足第一项。

T09-090　一致　逐点比较合取与第二标志，合取本就推出第二项，反向所需恰是每个满足第二项的对象也满足第一项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (par right : D → Prop), obtained (Generalization.mk (fullRectangle par right) par) ∧ obtained (Generalization.mk (fullRectangle par right) right) ∧ obtained (Generalization.mk right right) ∧ ((∃ (x : D), right x ∧ ¬par x) → Generalization.mk (fullRectangle par right) right ≠ Generalization.mk right right)
~~~

现行回译　按两个标志合成的定义，矩形都是平行四边形，也都有一对相互垂直的边。只留后一标志后，第二句仍真。若有具备后一标志而欠缺前一标志的图形，两句虽同真，主词概念已不同。

**[Read.Frege.rename](systems/parallel/Frege.md#rename)**

~~~text
∀ {D X : Type} (e : D → X) (r : X → X), (∀ a b, r a = r b → a = b) → (∃ d, r (e d) ≠ e d) → (∀ a b, r (e a) = r (e b) ↔ e a = e b) ∧ ¬(∀ a x, r (e a) = x ↔ e a = x)
~~~

所读回译　后接一个单射并实际移动至少一项，所有成对等式仍同真同假。再同外部指定的对象逐一比较就不可能全都保持。

T03-090　一致　单射既保留也反映成对相等。对实际移动的那一项，取原值作外部比较对象，相等的判断便会改变。

T07-064　一致　单射使后接前后的成对等式同真同假。取被移动项的原值作外部比较对象，逐项比较就有一处失效。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F O : Type} [DecidableEq O] (e : F → O) (p q : F) (t f : O), e p ≠ e q → t ≠ f → ∃ (s : O → O), s (e p) = t ∧ s (e q) = f ∧ (∀ (u v : F), s (e u) = s (e v) ↔ e u = e v) ∧ (e p ≠ t → s (e p) ≠ e p)
~~~

现行回译　任给两个异值程及相异的真、假，可以重新指派，使前者依次指真和假，而所有值程间的等式仍同真同假。若第一项原来不指真，改派后便与原指称相异。

**[Read.Frege.roots](systems/parallel/Frege.md#roots)**

~~~text
(∃ n : Int, n * n = 4) ∧ ¬ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

所读回译　整数域里四的平方根概念有实例，任何一个实例都不能排尽其他实例。

T03-082　一致　第一项保证有整数根，第二项否定有某个根等于其余所有根，合起来正是有实例而无唯一实例。

T11-024　一致　整数平方等于四有解，正二和负二使任何一个候选都无法成为唯一解。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
(∃ (x : Int), rootOf 4 x) ∧ (∀ (n : Int), thereIs (Wording.conceptWord (rootOf n)) = isFulfilled (Wording.conceptTitle (rootOf n)) ∧ ((∃ (x : Int), rootOf n x) ↔ isSquare n)) ∧ thereIs (Wording.conceptTitle (rootOf 4)) = none
~~~

现行回译　二是四的平方根。对整数 n，「有 n 的平方根」同「n 的平方根这个概念有满足者」有相同的成立条件，也等价于「n 是某数的平方」。把完整名称径放在第一句概念词的位置，得不到合式的判断。

**[Read.Frege.singleton](systems/parallel/Frege.md#singleton)**

~~~text
∀ {X : Type} (single : X → X) (z : X), (∀ x, single x ≠ z) → (∃ a, single a ≠ a) ∧ ¬(∀ a, single a = a)
~~~

所读回译　若各单件外延都异于空外延，至少在空外延这个对象上，把单件外延等同于其唯一成员的规定必失效。

T01-057　一致　前提适用于空外延自身，代入它即得其单件外延与它不同，直接见证存在不相等者并否定普遍相等。

T12-056　一致　把前提中的任意对象取为空外延 z，就有单件外延异于 z 本身，既给出了失败实例，也排除了普遍同一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (rep : A → (A → Prop) → Prop), (∀ (a : A) (P Q : A → Prop), rep a P → rep a Q → ∀ (x : A), P x ↔ Q x) → ((∀ (a : A), rep a fun (x : A) => x = a) → ∀ (a : A) (P : A → Prop), rep a P → ∀ (x : A), P x ↔ x = a) ∧ ((∃ (a : A), ∃ (P : A → Prop), rep a P ∧ ¬∃ (b : A), ∀ (x : A), P x ↔ x = b) → ¬∀ (a : A), rep a fun (x : A) => x = a)
~~~

现行回译　若这项规定普遍成立，凡以 a 为外延的概念便恰好只收 a。只要已有一个外延所对应的概念并非恰收一项，普遍规定就不能成立。

**[Read.Frege.six](systems/parallel/Frege.md#six)**

~~~text
∀ x y : Bool, compound x y = [x && y, !x || !y, !(x || y), x || y, y && !x, !y || x] ∧ (compound x y = compound y x ↔ x = y)
~~~

所读回译　六个真值依次为两者都真、至少一假、两者都假、至少一真、第二真而第一假、若第二真则第一真。交换后整列相等恰在两个输入同值时。

T01-061　一致　前四项交换输入不变，第五项为第二真且第一假，第六项为其否定。输入不同便会改变后两项。

T09-025　一致　六项中第五项是第二真第一假，第六项是其否定，即第二蕴涵第一。两输入异值时交换会改变第五项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type}, (∀ (p q : Prop), (joined Kind.fourth p q ↔ p ∨ q) ∧ (joined Kind.sixth p q ↔ q → p)) ∧ (∀ (k : Kind) (v : A → Prop) (t : Compound A Kind.first), holds v (express k t) ↔ holds v t) ∧ ∀ (k : Kind) (v w : A → Prop), (∀ (p : A), v p ↔ w p) → ∀ (t : Compound A k), holds v t ↔ holds w t
~~~

现行回译　第四种相当于包含同真的「或」，第六种相当于「若第二则第一」。把只用合取和否定写成的任意组合改用六种中的任一种及否定来写，真值不变。再把成分逐一换成同真值的思想，整个组合也保持真值。

**[Read.Frege.someone](systems/parallel/Frege.md#someone)**

~~~text
(∀ p q : Bool → Prop, (∀ x, p x → q x) → (∃ i, p i) → ∃ j, q j) ∧ ¬(∀ p q : Bool → Prop, ((∃ i, p i) → ∃ j, q j) → ∀ x, p x → q x)
~~~

所读回译　在两人域内，逐人蕴涵足以从有人满足前件推出有人满足后件。反向不保，因为两项可能分别由不同人满足。

T05-090　一致　逐人蕴涵可沿用前件见证，反过来两个存在式的见证可以分属两人，故不保证逐人蕴涵。

T09-052　一致　逐人蕴涵能沿用前件的同一见证推出后件存在。两人各自只满足一项时，存在蕴涵成立却不能逐人推出。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (murderer criminal : A → Prop), (linked murderer criminal ↔ ∀ (x : A), murderer x → criminal x) ∧ (linked murderer criminal ↔ ¬∃ (x : A), murderer x ∧ ¬criminal x)
~~~

现行回译　先让两处字眼同指一个待定对象，再把整句普遍化，所得是每个杀人犯都是罪犯，也就是不存在既为杀人犯又不是罪犯的人。

**[Read.Frege.squareNonneg](systems/parallel/Frege.md#squarenonneg)**

~~~text
∀ n : Int, 0 ≤ n*n
~~~

所读回译　任意整数与自身的积非负。

T04-062　一致　量词遍及全体整数，包括零和负数，不等式说每个整数乘自身的结果大于或等于零。

T09-081　一致　量词覆盖正、负整数和零，所断言的下界是零，允许零与自身的积取到该界。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {K : Type} (mul : K → K → K) (neg : K → K) (nonneg : K → Prop), (∀ (x : K), nonneg x ∨ nonneg (neg x)) → (∀ (x y : K), nonneg x → nonneg y → nonneg (mul x y)) → (∀ (x : K), mul (neg x) (neg x) = mul x x) → (∀ (x : K), nonneg (mul x x)) ∧ ∀ (b : K), ¬nonneg b → ¬∃ (x : K), mul x x = b
~~~

现行回译　在这三项条件下，每个平方都非负。给定一个不属于非负数的值，就没有数以它为平方。

**[Read.Frege.thresholds](systems/parallel/Frege.md#thresholds)**

~~~text
(∃ x : Int, x > 1 ∧ x > 0) ∧ (∃ x : Int, ¬(x > 1 ∧ x > 0)) ∧ (∀ x : Int, x > 1 → x > 0) ∧ ¬(∀ x : Int, x > 0 → x > 1)
~~~

所读回译　有时两式都真，有时不都真。从大于一却仍能推出大于零，反推不成。

T04-036　一致　前两项各给出一个见证，分别使合取成立和不成立。大于一恒蕴涵大于零，取一即可否定反向全称式。

T12-045　一致　整数二使两式同真，一使两式不都真且见证反推失败。任一大于一的整数则必大于零。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (less : A → A → Prop), (∀ (x : A), ¬less x x) → (∀ (x y z : A), less x y → less y z → less x z) → ∀ (zero one two three : A), less zero one → less one two → less two three → (less one two ∧ less zero two) ∧ (less one three ∧ less zero three) ∧ (¬less one one ∧ less zero one) ∧ (¬less one zero ∧ ¬less zero zero) ∧ subordinate (less one) (less zero) ∧ ¬subordinate (less zero) (less one) ∧ (¬subordinate (less zero) fun (x : A) => less x one) ∧ ¬subordinate (fun (x : A) => less x one) (less zero)
~~~

现行回译　在二和三上，头两个条件都真。在一上仅后一个真，在零上都假。大于一从属于大于零，反过来不成立。大于零与小于一则彼此都不从属，分别用一和零就能看出。

**[Read.Frege.twoObjects](systems/parallel/Frege.md#twoobjects)**

~~~text
∀ {X : Type} (i j : X), i ≠ j → ∀ e : (X → Prop) → X, ¬∀ p q, e p = e q → ∀ t, t ≠ e p → (p t ↔ q t)
~~~

所读回译　同一对象域至少有两个不同对象。任取从全部谓词到本域的函数，外延相同不足以总保证在这个外延之外处处判得相同。

T06-061　一致　域中有两个不同对象时，每个外延指定函数都容许两谓词取得同一值，却在这个值以外某处判得不同。

T11-078　一致　外延指函数 e 给出的域内对象。公式否定同一外延能保证两个谓词在该对象以外处处一致。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (u v : A), u ≠ v → ∀ (ext : (A → Prop) → A), ¬∀ (P Q : A → Prop), ext P = ext Q → ∀ (x : A), x ≠ ext P → P x → Q x
~~~

现行回译　即使只规定同外延时第一个概念在这个外延以外的每个实例都在第二个概念之下，这项规定也不能通行。

**[Read.Hegel.boroughs](systems/parallel/Hegel.md#boroughs)**

~~~text
∀ a b c d m n : Nat, 0 < m → a*n = b*m → a*d ≠ b*c → c*n ≠ d*m
~~~

所读回译　甲地原有正数席位，原人口的交叉乘积同席位配比相合。两地新旧人口交叉相乘不等，则新人口无法继续合于原有席位配比。

T06-093　一致　原席位数固定且甲地席位为正，原人口与席位的交叉积相等，新旧人口配比改变即排除新人口仍合原席位比。

T10-023　一致　正的 m 是甲地原席位。若新旧人口都合于这一席位配比，便应有 ad＝bc，题设已排除了这个等式。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {B : Type} (population : B → Nat) (canReturn : B → Prop), (∃ b, (population b = 2 ∨ population b = 3) ∧ canReturn b) → (∃ b, 100000 ≤ population b ∧ ¬canReturn b) → ∃ b c, population b < population c ∧ canReturn b ∧ ¬canReturn c ∧ b ≠ c
~~~

现行回译　如果有仅剩两三个居民仍有推派权的小镇，又有至少十万人的城市缺少这项权利，就存在人口更少的地方有权推派议员，人口更多的另一地反而没有此权。

**[Read.Hegel.completed](systems/parallel/Hegel.md#completed)**

~~~text
∃ E : Bool → Prop, ∃ I : Bool → Bool → Prop, (∀ x, E x ∧ I x x) ∧ (∀ x y, x ≠ y → ¬ I x y ∧ ¬ I y x) ∧ ¬ (∃ x, E x ∧ ∀ y, I y x)
~~~

所读回译　由两人中哪一个单独去做都能把事做成。若各自只在自己承办时才满足，则没有哪一位承办能使双方都满意。

T05-027　有差异　公式要求两人各在自己承办时确实满意。中文的“只在自己承办时才满足”仅排除别人承办时满意。

T08-047　一致　两人各自都能完成且仅满意自己承办的情形，任一承办者都会使另一人不满意。

现行回译　可以有这样的两人。由哪一个承办都能做成，承办者自己满意，另一位却不满意，两人互换仍然如此。因此无人能独自做成又使双方都满意。

**[Read.Hegel.divided](systems/parallel/Hegel.md#divided)**

~~~text
(∀ i, 1+1 < made i true + made i false) ∧ (∀ g, 1+1 < made true g + made false g) ∧ (∀ i, (∃ g, made i g = 0) ∧ ¬ (∀ g, 0 < made i g)) ∧ (∀ i g, made i g = 0 → made (!i) g = 3)
~~~

所读回译　原先每人每种各一件。新表里每人总数、每种总数都超过二。每人都少一种，缺的那种全由另一人生产三件。

T02-036　一致　行和列的总数都大于原先的一加一。各行都有零项，且零项所在列的另一人恰生产三件。

T08-091　一致　每行每列的总数都超过二。每人都有产量为零的一种，该项在另一人的对应位置恰为三。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W G : Type} (needs produces : W → G → Prop) (before after : W → Nat) (w : W), before w < after w → (∃ g, needs w g ∧ ¬produces w g) → (∀ g, needs w g → ∃ v, produces v g) → before w < after w ∧ ∃ g, needs w g ∧ (∃ v, v ≠ w ∧ produces v g) ∧ ∀ v, produces v g → v ≠ w
~~~

现行回译　若一位劳动者的产量提高，所需之物都有人生产，其中有一种他自己不生产，那么在产量提高的同时，他有一项需要对应的生产者确实存在，且任何生产这种物品的都是别人。

**[Read.Hegel.foundation](systems/parallel/Hegel.md#foundation)**

~~~text
∀ {X B P N : Type} (b : X → B) (p : X → P) (n : B → N), (∃ x y, b x = b y ∧ p x ≠ p y) → ¬ Fixes (fun x => n (b x)) p ∧ ∀ f : X → N, Fixes b f → ¬ Fixes f p
~~~

所读回译　只要有两种情形的基础记录相同而布置不同，给基础另起名称便不能决定布置。任何随基础相同而相同的指标也不能决定布置。

T01-062　一致　同一对基础相同、布置有别的情形，在改名后和任何由基础决定的指标下都同值，仍无法决定布置。

T09-007　一致　基础相同的两例经重命名仍同值，随基础确定的任何指标也都同值，故都分不出两例不同的布置。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (supports explains externalToWeight : D → Prop) (standing arrangement : D), explains standing → supports arrangement → externalToWeight arrangement → (∀ d, externalToWeight d → ¬ explains d) → standing ≠ arrangement ∧ (∃ d, supports d ∧ ¬ explains d) ∧ ¬ (∀ d, supports d → explains d)
~~~

现行回译　若重性足以说明立稳，为居室的安排提供基础，安排本身却外在于重性，那么按外在于重性的规定不能单凭它来说明这一前提，立稳与安排有别，重性给某项规定提供基础也不足以说它说明了这项规定。

**[Read.Hegel.hours](systems/parallel/Hegel.md#hours)**

~~~text
∃ R : Nat → Nat → Prop, (∀ i, ∃ n, ∀ t, R i t → t < n) ∧ (∀ i j t, R i t → R j t → i = j) ∧ (∀ t, ∃ i, R i t) ∧ ¬ (∃ i, ∀ t, R i t)
~~~

所读回译　每份约定只占有界时段，各份互不重叠。每个时段都能被占用，却没有一份占去所有时间。

T03-089　一致　各份分别有时间上界，同一时刻只归一份。每时都有某份覆盖，却没有单独一份覆盖所有时刻。

T08-098　一致　每份约定各有时间上界，同一时段至多属于一份。全体逐时覆盖，却没有一份能独自覆盖所有时间。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {G T P E : Type} (time : T → Prop) (product : P → Prop) (expression : E → Prop) (givesTime : G → T → Prop) (givesProduct : G → P → Prop) (givesExpression : G → E → Prop) (activity personality lawful : G → Prop), (∀ g, (∀ t, time t → givesTime g t) → (∀ p, product p → givesProduct g p) → ∀ e, expression e → givesExpression g e) → (∀ g, (∀ e, expression e → givesExpression g e) → activity g) → (∀ g, activity g → personality g) → (∀ g, lawful g → ¬personality g) → ∀ g, (∀ t, time t → givesTime g t) → (∀ p, product p → givesProduct g p) → activity g ∧ personality g ∧ ¬lawful g
~~~

现行回译　若将全部劳动时间和全部生产一并交出就涵盖活动能力的全部表现，交出全部表现也就交出了普遍活动本身，因而交出人格，而人格不可合法让与，那么这样交出时间和生产的总体，便让出了活动和人格，因而不合乎法。

**[Read.Hegel.midnight](systems/parallel/Hegel.md#midnight)**

~~~text
∀ {T : Type} (N : T → Prop) (a b : T), N a → ¬ N b → (∃ R : T → Prop, (∀ t, R t ↔ N a) ∧ R b) ∧ ¬ ∃ p : Prop, (p ↔ N a) ∧ (p ↔ N b)
~~~

所读回译　书写时是夜，重读时已非夜。若记录总据书写时判定，则重读时记录仍真。不存在一个固定真值的命题，既与书写时为夜等值又与重读时为夜等值。

T01-090　一致　记录可恒取书写时的夜晚判断，重读时仍真。两时刻的夜晚判断一真一假，无法同时与一个固定命题等值。

T12-082　有差异　公式断言存在一份始终据书写时判定且重读仍真的记录。中文只说若这样判定则仍真，没有断言这种记录存在。

现行回译　若书写时是夜，重读时已非夜，就可以给出一份记录，它在任一时刻的真假都同书写时是否为夜相合，重读时也为真。同时没有一个命题既与书写时为夜等值，又与重读时为夜等值。

**[Read.Hegel.paint](systems/parallel/Hegel.md#paint)**

~~~text
wall true false = Hue.blue ∧ wall false true = Hue.yellow ∧ wall true true = Hue.green ∧ (∀ read : Bool → Hue, (∃ b y, read b ≠ wall b y) ∧ (∃ b y, read y ≠ wall b y))
~~~

所读回译　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只问有无一层的读色规则，就蓝层或就黄层使用，各会有失误的场合。

T05-038　一致　单蓝、单黄、叠色三格吻合，任取单输入规则，读蓝层与读黄层分别都能找到误判。

T11-095　一致　单蓝、单黄和叠色取值分别为蓝、黄、绿。只读蓝层或只读黄层都各有反例，两次反例可不同。

现行回译　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只据有无蓝漆判色的规则都有失误之处，只据有无黄漆也一样。

**[Read.Hegel.practical](systems/parallel/Hegel.md#practical)**

~~~text
∀ {O : Type} (s : Bool → O), ((∃ f : O → Bool, ∀ i, achieves i (f (s i))) ↔ s true ≠ s false) ∧ (∀ i, ∃ a, achieves i a) ∧ ¬ (∃ a, ∀ i, achieves i a)
~~~

所读回译　两种情形各需相应做法。按所见行事而总能成功，当且仅当所见能分辨两种情形。每一情形有办法，却没有一个做法在两处都行。

T06-082　一致　同一观察策略通用于两种情形恰需观察结果有别。逐情形可选成功做法，也明说不存在一项通用做法。

T07-006　一致　成功要求做法等于情形。所见有别恰能分别指定做法，各自有解与共用一解的量词也分清了。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (realized repeats forgets appearsSingle reflects : A → Prop), (∀ a, realized a → repeats a → forgets a ∧ appearsSingle a) → (∀ a, reflects a → ¬ forgets a) → ∀ a, realized a → (repeats a → appearsSingle a) ∧ (reflects a → ¬ repeats a)
~~~

现行回译　若实行后仍重复原先的预设便忘却了已成的改变，使实行只显为一个个别行动，而反思这一实行就不会忘却该改变，那么在已经实行的条件下，重复预设使行动显为个别，反思实行则排除这一重复。

**[Read.Hegel.repeated](systems/parallel/Hegel.md#repeated)**

~~~text
∀ a b x : Int, solves a b x → solves a b (a-x) ∧ (2*x-a = 0 ↔ x = a-x) ∧ (2*x-a = 0 ↔ ∀ t, solves a b t → t = x) ∧ (solves 3 4 4 ∧ 2*(4:Int)-3 ≠ 0) ∧ (solves 6 (-9) 3 ∧ 2*(3:Int)-6 = 0)
~~~

所读回译　整数根 x 满足 x²−ax−b＝0，a−x 也为根。导式为零当且仅当两根重合，也等价于没有别的整数根。系数三、四与六、负九各举一例。

T04-008　一致　从根得到另一根，导式为零分别等价于两根重合和整数根唯一。两组系数取根四与三，依次对应导式非零和为零。

T07-025　有差异　回译只列两组系数。公式还指明第一例取根四且导式非零，第二例取根三且导式为零，这两项未译出。

现行回译　取整数 a、b、x，若 x 解 x²−ax−b＝0，则 a−x 也为根。导式 2x−a 为零与 x＝a−x 等价，也与 x 是唯一整数根等价。另在 a＝3、b＝4 时，4 为根且导式非零，a＝6、b＝−9 时，3 为根且导式为零。

**[Read.Hegel.reprisal](systems/parallel/Hegel.md#reprisal)**

~~~text
∀ {X : Type} (I : X → Prop) (R : X → X → Prop), (∃ x, I x) → (∀ x, I x → ∃ y, R x y ∧ I y) → ¬ ∃ n : X → Nat, ∀ x y, I x → R x y → I y → n y < n x
~~~

所读回译　有初次侵害，而且每次侵害都至少有一种回应也算侵害，就不可能给事件编自然数，使每当这样从侵害到新的侵害时数字都严格减小。

T03-085　一致　取任一侵害为起点，每次都有仍属侵害的回应。若沿所有这种回应严格递减，便与侵害编号有最小值冲突。

T07-084　一致　侵害类非空，且每项至少有一个仍属侵害的回应。若所有此类回应都使编号下降，编号最小的侵害就无法有这样的回应。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (injury reprisal justContent privateAct : E → Prop) (answers : E → E → Prop), (∀ x y, injury x → answers x y → reprisal y → justContent y ∧ privateAct y) → (∀ y, reprisal y → privateAct y → injury y) → ∀ x y z, injury x → answers x y → reprisal y → answers y z → reprisal z → (justContent y ∧ injury y) ∧ (justContent z ∧ injury z)
~~~

现行回译　若对侵害作出的私人复仇在报偿内容上正当，在作为私人行动的形式上又成了侵害，那么当一次复仇再招来复仇，两次行动就各有这两项规定。

**[Read.Hegel.together](systems/parallel/Hegel.md#together)**

~~~text
∀ R : Nat → Nat → Prop, (∀ c t u, t ≤ u → R c t → R c u) → (∀ c, ∃ t, R c t) → (∀ n, ∃ t, ∀ c, c < n → R c t) ∧ (∃ F : Nat → Nat → Prop, (∀ c t u, t ≤ u → F c t → F c u) ∧ (∀ c, ∃ t, F c t) ∧ ¬ (∃ t, ∀ c, F c t))
~~~

所读回译　条件一经具备便保持，且每项终能具备，则任取有限初段总有同一时刻全部齐备。若扩及整个无穷表，即使仍然保持，也可能没有这种时刻。

T03-067　一致　每项终会具备并保持，故每个有限初段都能选到段内各项齐备的时刻。另有关系满足两条件却无全表共同时间。

T11-035　一致　对每个有限初段可另选一个共同时间，后项另构保持且逐项终能具备的关系，排除全表的共同时间。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {C D : Type} (condition present : C → Prop) (belongs : D → Prop) (inCondition : D → C → Prop), (∀ d, belongs d → ∃ c, condition c ∧ inCondition d c) → (∀ d c, condition c → inCondition d c → belongs d) → (∀ c, condition c → present c) → ∀ d, belongs d ↔ ∃ c, condition c ∧ present c ∧ inCondition d c
~~~

现行回译　若事情的每项规定都能在某项条件中找到，在条件中如此列入的内容也都属于这件事，则条件齐备时，属于这件事的规定恰是能在已具备的条件里找到的这些规定。

**[Read.Hegel.tools](systems/parallel/Hegel.md#tools)**

~~~text
∀ w r d : Nat, r ≤ w → (∀ p, p ≤ d ∧ p+r ≤ w ↔ p ≤ min d (w-r)) ∧ (d ≤ w-r ↔ d+r ≤ w) ∧ (r > 0 → ¬ (w+r ≤ w))
~~~

所读回译　财产足够留出预定部分时，能付的款不超过所欠与剩余财产中较小的一项，反向也成立。全额清偿须在留足后仍够用。须留正额就不能全数交出。

T06-084　一致　付款上限是债额与留存后余额的较小者。债额加留存不超过财产恰能付清，须留正数时付出全部财产便会超限。

T09-087　一致　预留后可付额受债额和余额的较小者限制。足额清偿恰须债额加预留额不超财产，预留为正则交尽财产必超限。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (belongToCreditors : X → Prop) (sustains : (X → Prop) → Prop) (kept : X → Prop), (∀ x, kept x → belongToCreditors x) → sustains kept → ∀ x, (∀ r, (∀ y, r y → belongToCreditors y) → sustains r → r x) → kept x ∧ belongToCreditors x
~~~

现行回译　在属于债权人的货物中，留给债务人的一组物品须能维持相应的生计。若一件工具在每一种能维持这种生计的保留方案中都不可少，它就在留给债务人的物品中，也属原来计归债权人的那批财物。

**[Read.Hume.appendix](systems/parallel/Hume.md#appendix)**

~~~text
∃ (p : Nat → Nat) (T M : Nat → Nat → Prop) (u v : Nat → Nat), (∀ i j, i ≠ j → p i ≠ p j) ∧ (∀ i j, p i ≠ p j → ¬ T i j) ∧ M 1 0 ∧ (∀ i j, M i j → u i = u j ∧ v i = v j) ∧ u 0 = u 2 ∧ v 0 ≠ v 2
~~~

所读回译　各次知觉不同，不知觉到其间的真实纽带，有一次记起另一次。两种归组都把记忆相连者归在一起，却对第零次和第二次是否同组给出不同答案。

T01-046　有差异　中文只说有一次记起另一次。公式指定第一次记起第零次，故两种归组都须把零与一归在一起，中文未固定这层联系。

T07-012　有差异　“有一次记起另一次”没有指明哪两次。公式指定第一次记起第零次，故两种归组还须都把一和零归在一起。

现行回译　可以使各次知觉互异，任两次不同知觉间都觉察不到真实纽带，第 1 次记起第 0 次。两种归组 u、v 都将凡由记忆相连的两次归在同组。第 0 次与第 2 次在 u 中同组，在 v 中异组。

**[Read.Hume.evidence](systems/parallel/Hume.md#evidence)**

~~~text
∃ T I D M : Nat → Prop, (∀ i, I i ∨ D i → T i) ∧ (∃ i, T i ∧ M i ∧ ¬ I i ∧ ¬ D i) ∧ (∃ i, ¬ T i ∧ M i) ∧ (∃ i, I i) ∧ (∃ i, D i)
~~~

所读回译　把直观与证明设成保真。有事实证据而不靠这两途的一例可以为真，同时也容许另一个有事实支持的判断最终落空。

T02-092　有差异　中文说明直观和证明保真，却漏了公式末尾分别要求有直观实例、有证明实例。两途都空也可满足保真条件。

T08-032　有差异　公式末两项还要求直观与证明各有实例。中文只说两途保真，两途都没有实例也符合这句话。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {J : Type} (A I D M : J → Prop) (m : J), A m → M m → ¬ I m → ¬ D m → (∃ j, M j ∧ A j ∧ ¬ I j ∧ ¬ D j) ∧ ¬ (∀ j, ¬ I j → ¬ D j → ¬ A j)
~~~

现行回译　设辩护者肯定命题 m，认为它有事实证据，却不归入直观或演证。那么确有由事实证据支持、得到他肯定而不属直观或演证的命题。断不能一概从后两类根据的缺席推出他不肯定这项命题。

**[Read.Hume.faces](systems/parallel/Hume.md#faces)**

~~~text
die.length = 6 ∧ (die.filter id).length = 2*(die.filter Bool.not).length ∧ (die.filter Bool.not).length = 2 ∧ ∃ w : Nat, 4*1 < 2*w
~~~

所读回译　六个面中一种图样有两面，另一种数量加倍。若四面每面各重一份，余下两面每面都重过两份，后两面所得总量就超过前四面。

T04-092　有差异　公式只要求存在一个共同重量w使两面合计超过四份。中文断言凡两面各重过两份便必超出，且不要求两面等重。

T12-027　有差异　末项只要求存在一个共同自然数权重 w 使两面总重超过四份。中文改为凡两面各重过两份就有此结果。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
die.length = 6 ∧ (die.filter id).length = 4 ∧ (die.filter Bool.not).length = 2 ∧ ∀ w : Nat, 0 < w → (die.filter id).length * w - (die.filter Bool.not).length * w = 2*w ∧ 0 < 2*w
~~~

现行回译　骰子共六面。四面带同一图样，另两面带另一图样。每面若各有 w 份冲力，w 是正整数，按图样汇集再相抵，前者多出 2w 份，这个余量为正。

**[Read.Hume.otherSource](systems/parallel/Hume.md#othersource)**

~~~text
∃ A B : Bool → Prop, A true ∧ B true ∧ (∀ i, A i → B i) ∧ ¬ A false ∧ B false ∧ ¬ (¬ A false → ¬ B false)
~~~

所读回译　可以让原场合先有甲后有乙，各场合有甲都跟上乙。在指定的撤去甲的场合，甲没有出现而乙出现，故这一场合不支持无甲则无乙。

T05-002　一致　把甲、乙分别记作前后两项，各场合有甲都有乙，原场合二者俱有，撤甲后仍有乙使“无甲则无乙”为假。

T12-004　一致　可把甲、乙分别放在先后两段作例。原场合两者都有，撤去甲的场合只有乙，有甲必有乙仍成立，无甲则无乙却失败。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
¬ (∀ A B : Bool → Prop, A true → B true → (∀ i, A i → B i) → (¬ A false → ¬ B false))
~~~

现行回译　原场合有甲且随后有乙，凡有甲的场合都跟着乙。单凭这些条件，不能一概推出在指定的另一个场合没有甲就没有乙。

**[Read.Hume.rowers](systems/parallel/Hume.md#rowers)**

~~~text
∀ L R : Prop, (L → R) ∧ (R → L) → ((L ∨ R) ↔ (L ∧ R)) ∧ (∃ x y : Prop, (x → y) ∧ (y → x) ∧ ¬ x ∧ ¬ y) ∧ (∃ x y : Prop, (x → y) ∧ (y → x) ∧ x ∧ y)
~~~

所读回译　互给条件句时，有一边行动就等于两边都行动。可另举满足相同条件型式的两组例子，一组双方都没有行动，另一组都行动了。

T04-081　一致　双向蕴涵使任一方行动便有双方行动。另两组见证分别为都不行动和都行动，均满足同一对条件句。

T11-089　一致　互相蕴涵使至少一方行动等价于双方行动。两个另取的命题对分别同假和同真，都保留双向蕴涵。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ I S E P : Bool → Prop, (∀ p : Bool, I p → S (!p) → E p) → (∀ p, I p → E p → P p) → (∀ p, I p) → (∀ p, S p) → ∀ p, E p ∧ P p
~~~

现行回译　设各人在感到共同利益又得知对方也表示了这个意思时，便预期对方会划，在有这份利益意识和预期时便动桨。两人都感到有共同利益，也都向对方表明了这点且为对方所知，那么两人都预期对方会划，自己也划。

**[Read.Husserl.beyond](systems/parallel/Husserl.md#beyond)**

~~~text
∀ n : Nat, ∃ f g : Nat → Bool, (∀ j, j < n → f j = true ∧ g j = true) ∧ (∀ j, f j = true) ∧ g n = false
~~~

所读回译　给定任意有限长度，有两份列举在这以前处处都肯定。一份始终肯定，另一份到下一个位置就否定。

T03-007　一致　前 n 个位置两列同真。第一列始终为真，第二列在编号 n 处为假，随后取值未作规定。

T08-054　一致　两份列举在小于 n 的位置同为肯定。第一份始终肯定，第二份在编号 n 处否定，后续取值未定。

现行回译　只记一项特征有无。无论给定多长的有限开头，都有两列在这段开头处处肯定。一列始终肯定，另一列紧接着就否定。

**[Read.Husserl.carry](systems/parallel/Husserl.md#carry)**

~~~text
∀ l : List Nat, digits l → digits (addOne l) ∧ numeral (addOne l) = numeral l + 1
~~~

所读回译　对由合法十进数字组成的任意有限串，以低位在先写下。按逢九置零向高位进一的规则变换，所得仍是一串合法数字，所表示的数恰好增加一。

T04-046　一致　数值递归把首位当个位，遇九置零并递归进位。结论同时保证新串各位合法及数值恰增加一。

T09-029　一致　数值定义把表头作个位，遇九置零后向表尾递归。结论同时保证各位仍合法和全串数值加一。

现行回译　把任意有限串合法的十进制数字从低位写起。给它加一，逢九置零进位，结果仍是合法数字串，所表示的数恰好增加一。

**[Read.Husserl.colour](systems/parallel/Husserl.md#colour)**

~~~text
∀ t : Bool, appears (!t) false = appears t true ∧ appears (!t) false ≠ appears t false ∧ ¬(∀ x y a b, appears x a = appears y b → x = y)
~~~

所读回译　在这套简化对应中，换物的状态和换一个感官条件会给出同样的显现。保持另一感官条件不动，两种物态又可有别。跨条件的相同读数不足以认定物态相同。

T04-019　一致　异或使只换物态与只换感官得到相同读数，固定感官再换物态则读数不同，故跨条件读数不能唯一确定物态。

T09-019　一致　异或中只翻转物态与只翻转感官条件读数相同，固定条件时两物态读数不同，跨条件无法由读数认定物态。

现行回译　在一次读数里，物的状态变动和感官条件变动能有同样的结果。让另一种查验条件保持不变，就能分辨两种物态。

**[Read.Husserl.correction](systems/parallel/Husserl.md#correction)**

~~~text
∀ {I A : Type} [DecidableEq I] (s : I → A) (i k : I) (a : A), a ≠ s i → k ≠ i → (∀ j, amend s i a j ≠ s j ↔ j = i) ∧ amend s i a k = s k ∧ amend (amend s i a) i (s i) = s
~~~

所读回译　改换一个位置原有的预期，且新旧不同。只在该处预期被改写，另一个位置仍旧。若另存旧值，还可把原表恢复出来。

T02-026　一致　新旧值不同使改动位置恰为 i，异位 k 的值不变，把旧值写回 i 就恢复整个函数。

T12-044　一致　新旧值有别使改变恰发生在指定位置，另一个位置取值不动。在原位置写回旧值就恢复整张表。

现行回译　把一处预期换成不同的值，改动恰在这一处，别处保持。若有原值，再写回去就能复原这张表。

**[Read.Husserl.cover](systems/parallel/Husserl.md#cover)**

~~~text
∀ {I D : Type} (p : I → Option D) (x : I → D), confirms p x → ∀ i y, p i = none → y ≠ x i → ∀ [DecidableEq I], confirms p (amend x i y) ∧ x ≠ amend x i y ∧ (∀ a b : I → D, confirms (fun j => some (a j)) b → ∀ j, a j = b j)
~~~

所读回译　一个未提出要求的位置若可换值，改变那里仍满足全部原要求，所给的两份内容却不同。若每一位置都有指定值且全都满足，就有逐点相同的保证。

T04-023　一致　原内容已满足要求，改动未指定处且换成异值，仍满足要求而内容有别。每处都指定时则逐点相同。

T09-066　一致　未指定处改成异值不影响已有要求，却使函数不同。最后一项另说明处处指定时，满足要求就逐点等于指定函数。

现行回译　一张完整记录满足原先各项要求。若有一处原未作要求，改填另一值，所得记录仍满足所有要求。若每处都已指定，则满足要求的记录与原指定逐项相等。

**[Read.Husserl.definite](systems/parallel/Husserl.md#definite)**

~~~text
∀ {M : Type} (p : M → Prop) (a : M), p a → (∀ f : M → Prop, f a ∨ ¬f a) → (resolves p ↔ ∀ b, p b → b = a)
~~~

所读回译　已给一个容许的解释，在它上对任一谓词取排中。若每个谓词都在全部容许解释间一致肯定或一致否认，其他容许解释就只能等于它，反过来也成立。

T05-078　一致　固定一个容许解释并在该点取排中，谓词在全部容许解释上一致与该解释唯一恰成双向条件。

T10-083　一致　给定容许的 a，以等于 a 为谓词即可排除其他解释。反向在 a 上用排中，就把任一谓词的肯否传到全部容许解释。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {L M : Type} (old : L → Prop) (expanded : M → Prop) (embed : L → M) (neg : L → L), (∀ p, old p ∨ old (neg p)) → (∀ p, old p → expanded (embed p)) → (∀ p, expanded (embed p) → ¬ expanded (embed (neg p))) → ∀ p, expanded (embed p) → old p
~~~

现行回译　设原系统能推出各旧命题或其否定，扩充保留原有的推论，且不会把一对相反的旧命题都推出。若扩充推出旧命题 p，原系统必能推出 p，否则原系统能推出其否定，扩充就会同时推出两项。

**[Read.Husserl.doll](systems/parallel/Husserl.md#doll)**

~~~text
stairs.lady = exposed.lady ∧ stairs.posited ≠ exposed.posited ∧ exposed.model = true ∧ exposed.depicts = false ∧ ¬(∃ f : Bool → Bool, ∀ x, (x = stairs ∨ x = exposed) → f x.lady = x.posited)
~~~

所读回译　两次可保留女士形象，对她在此的确信却不同。后一次认出人偶且不按某人的肖像使用。只凭女士形象在不在，无法重建两次的确信。

T01-029　一致　两次女士形象相同而确信相反，后次人偶为真、肖像为假，所以形象一项不能决定确信。

T10-044　一致　两次都有女士形象而确信不同，后一次认作人偶且未用于描绘他人。同一形象值无法经单一函数给出两种确信。

现行回译　前后都显现一位女士，确信眼前有真人这一项却改变了。后一刻已经认出人偶，也没有把它当成某人的画像。只记女士是否显现，就读不出前后不同的确信。

**[Read.Husserl.doubt](systems/parallel/Husserl.md#doubt)**

~~~text
∀ {D : Type} (p : D → Prop) (a b : D), p a → p b → a ≠ b → ∃ f g : Field D, f.possible = p ∧ g.possible = p ∧ (¬∃ i, f.urged i) ∧ ¬contends f ∧ contends g
~~~

所读回译　只要候选中至少有两个不同者，就能造出候选全同的两个状态。一处没有单项突出主张自己，两项也不争持。另一处有两项相争。

T02-044　一致　两个状态的候选都等于 p。前者无突出者且无争持，后者有两个相异的突出者同时争持。

T07-031　一致　两个状态的候选都固定为 p。第一处没有被突出的一项，第二处则存在两个不同且都被突出的候选。

现行回译　给定一个至少有两项的候选范围。可以让其中没有一项得到特别支持，也可以让两项各获支持。两份记录所容许的候选相同，争持的情形有别。

**[Read.Husserl.elapsed](systems/parallel/Husserl.md#elapsed)**

~~~text
∀ i w : Nat, 0 < w → ¬ still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

所读回译　取一段任意正长度的保留区间。刚出现的一项尚不算过去，下一刻留在区间，期后离开。可以另有一种回忆只对过去发生，下一刻没有回忆这一项，待区间过了却能再想起。

T05-031　一致　保留从出现之后算至区间末端，另取的回忆关系只向过去，下一刻与期后的两个取值相反。

T11-008　一致　保留区间左开右闭，出现时不在内，下一刻在内。另设的回忆关系只及过去，可先无而期后有。

现行回译　给保留区间取任意一个正整数长度。刚出现的一项在下一刻算作刚逝，区间过后退出。还可以另设一种回忆，所忆总在过去，下一刻尚未回忆这一项，等区间过后才又想起它。

**[Read.Husserl.engraving](systems/parallel/Husserl.md#engraving)**

~~~text
∀ {X : Type} (a : X) (k : Nat), (∀ p : Bool, suspend (some p) = some none ∧ (suspend (some p)).bind suspend = none) ∧ depth (nest a k) = k ∧ nest a (k+1) ≠ nest a k
~~~

所读回译　给定一次肯定或否定立场，可中性化，所得状态无立场再供同一操作。对同一材料逐层想象，第 k 层深度为 k，再加一层结构有变。

T03-079　一致　中性化先成功给出空立场，再次操作无结果。另对同一材料，嵌套深度等于层数，相邻层构造不同。

T11-017　一致　肯定和否定经一次中性化都无立场可再处理。想象的深度等于层数，相邻两层结构不同。

现行回译　给定一次肯定或否定的立场，中性化以后已无原立场可供再次操作。把同一材料逐层放进想象，第 k 层深度为 k，再加一层结构就改变。

**[Read.Husserl.finitude](systems/parallel/Husserl.md#finitude)**

~~~text
(∀ n, ∃ b, retrace b n) ∧ ¬(∃ b, ∀ n, retrace b n) ∧ (∀ a b, ∃ n, ¬retrace (a+b) n)
~~~

所读回译　每一给定的有限长度都有足够大的有限容量。没有一个固定有限容量足以包揽一切长度。任取两个有限容量相加，仍有超出的长度。

T02-087　一致　每个长度可单独配足容量，却没有统一容量适合全部长度，任意两容量之和也仍可被某个长度超过。

T10-010　一致　每个长度可单配容量，量词互换后的统一容量被否定。两容量相加仍可取比和大一的长度。

现行回译　每一条给定的有限链都有足够大的有限容量可供重作。先固定一份容量，总有一条更长的链。任取两份有限容量相加，仍有超出的长度。

**[Read.Husserl.genus](systems/parallel/Husserl.md#genus)**

~~~text
hue .red ∧ form .triangle ∧ ¬(∃ p : Kind → Prop, p .red ∧ p .triangle ∧ ((∀ x, p x → hue x) ∨ (∀ x, p x → form x))) ∧ (∃ q : Kind → Prop, ∀ x, q x)
~~~

所读回译　红落在颜色项，三角形落在形状项。只收颜色或只收形状的条件无法兼收二者。形式上全收的条件却写得出来。

T06-059　一致　红和三角形分属颜色与形状。限制在其中任一类就不能兼收二者，同时仍存在包含所有项的条件。

T12-093　一致　红与三角形分属颜色和形状。给同一谓词整体加上任一种类限制都无法兼收两者，另取恒真谓词则可全收。

现行回译　红属于颜色，三角形属于形状。只容颜色或只容形状的条件不能兼收两者。在统一的变量范围里却能写出对每一项都成立的条件。

**[Read.Husserl.horizon](systems/parallel/Husserl.md#horizon)**

~~~text
∃ c p : Bool → Prop, (∀ i, c i) ∧ (∃ i, p i) ∧ (∃ j, ¬p j) ∧ ¬(∀ q : Bool → Prop, (∃ i, c i ∧ q i) → ∀ i, q i)
~~~

所读回译　有两种描述可同保一项核心判断，却在一件过去的事上分开。不能把同这一核心相容的每一项内容都推作两份描述共有。

T03-072　一致　核心判断在两份描述中都真，过去事项却一真一假。取该事项就能反驳凡与核心相容者都共有。

T09-009　一致　两个布尔位置都保留核心，过去事项有真有假。它在一处与核心同真，已足以反驳向两处推广的规则。

现行回译　两种叙述能保留共同的核心，却在一件往事上有所出入。与核心相容的内容中，有些只属于一份叙述。

**[Read.Husserl.intervals](systems/parallel/Husserl.md#intervals)**

~~~text
∀ k : Nat, (∀ i j, graduation k i = graduation k j ↔ i = j) ∧ (∀ i j, graduation k i < graduation k j ↔ i < j) ∧ (graduation k 1 - graduation k 0 = graduation k 2 - graduation k 1 ↔ k = 0)
~~~

所读回译　保留零点，把序号为正的刻线都向右移 k 个单位。重合和严格先后关系完全保留，头两段间距相等当且仅当 k 为零。

T05-094　一致　零点不动、正刻线同移使相等和次序双向保留，头两段分别长一加 k 与一，恰在 k 为零时相等。

T08-003　一致　刻度零不动，正序号加 k，前两段长分别为 1+k 和 1，故恰在 k 为零时相等，次序始终保持。

现行回译　保留零点，把序号为正的刻线都向右移 k 个单位。重合和严格先后关系仍旧，头两段间距相等当且仅当 k 为零。

**[Read.Husserl.letterI](systems/parallel/Husserl.md#letteri)**

~~~text
∀ {E W X : Type} (sign : E → W) (who : E → X) (i j : E), sign i = sign j → who i ≠ who j → ¬(∃ r : W → X, ∀ e, r (sign e) = who e) ∧ (∃ f : W → E → X, ∀ e, f (sign e) e = who e)
~~~

所读回译　若两个场合字样相同、说者不同，就没有只按字样识别每个场合说者的函数。把场合也作为输入，便有一个函数能逐次给出说者。

T06-054　一致　字样相同而说者不同使只取字样的函数无法逐次正确，加入场合后要求同一函数在每个场合都答对。

T08-071　一致　相同字样不能由同一个函数值给出两个不同说者。加上场合后，逐次取该场合的说者就可满足要求。

现行回译　两个场合的字样相同，写者有别，单从字样便无法逐次给出写者。加进写明作者的场合记录，就能逐次指明。

**[Read.Husserl.norm](systems/parallel/Husserl.md#norm)**

~~~text
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∃ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

所读回译　好例中有符合也有不符合某性质的，照好例必须全都具备来读，该性质既不必具备也不被禁止。若把范围缩到现实中的好例，可以把现实范围取空，使两项全称式一同成立。

T05-023　一致　好例中正反实例使两种必然性都失败。取空的现实范围正可见证末尾两个全称式同真。

T08-046　一致　两种好例分别排除全都具备和全都不具备。现实范围取空时，两项限制后的全称式都真。

现行回译　按一切好例都须具备来读「应当」，这项性质既不必具备，也可以具备。若再加一道限制，把所取的现实范围置空，要求具备和要求不具备的两个全称式就同时成立。

**[Read.Husserl.orientation](systems/parallel/Husserl.md#orientation)**

~~~text
∀ c d x k : Int, fromHere c c = 0 ∧ fromHere (c+k) (x+k) = fromHere c x ∧ (fromHere c x = fromHere d x ↔ c = d) ∧ (fromHere (c+k) x = fromHere c x ↔ k = 0)
~~~

所读回译　自身相对位置为零。中心与对象同移保持相对位置。对同一固定点，同轴读数相同恰须中心相同，单移中心保持读数恰须位移为零。

T04-043　一致　相对读数是对象位置减中心位置，故同点为零、同移不变。对象固定时读数相等恰需中心相同，单移量因此只能为零。

T09-085　一致　读数取对象减中心，自身为零，同移相消。固定对象后读数相等恰须中心相同，单移中心则恰须位移为零。

现行回译　自身相对位置为零。中心与对象同移，相对位置不变。在同一条轴上，同一固定点的两个读数相等恰好在两个中心重合时。单移中心而不改读数，位移只能是零。

**[Read.Husserl.other](systems/parallel/Husserl.md#other)**

~~~text
∀ {S X : Type} (M : S → S → Prop) (D C : S → X → Prop) (s : S) (b a : X), C s b → C s a → canPresent M D s b → (∀ t, M s t → ¬ D t a) → b ≠ a ∧ ¬ (∀ x, C s x → canPresent M D s x) ∧ ¬ (∀ x, C s x → ¬ canPresent M D s x)
~~~

所读回译　两项都随当前经验一同被意指。一项可以由本人换位亲见，另一项在任何这样的换位中都不能。两者有别，因而对全部共同意指的内容一律肯定或一律排除可亲见性，都不成立。

T03-092　一致　两项都被共同意指，b 可以由本人换位亲见，a 在每次允许的换位中都不可见，所以两者不同且两种全称判断皆假。

T09-005　一致　同一经验中，前项有可到达且能亲见的情形，后项在一切可达情形都不见，故两项有别且各驳倒一种全称说法。

现行回译　在同一出发点，两项都一同被意指。我能移到一个位置亲见其中一项，对另一项却没有这样的去处。因而两项有别，共同被意指的范围既有能由我亲见的，也有不能的。

**[Read.Husserl.piano](systems/parallel/Husserl.md#piano)**

~~~text
performs true false true = performs false true true ∧ performs true true false = false ∧ performs true true true = true ∧ ¬(∀ u v a b c d, performs u a b = performs v c d → u = v)
~~~

所读回译　按具备技巧、有意愿、当时条件允许三项合取，能而不愿同愿而不会均没有演奏。前两项都有仍可受阻。三项都给时才按例约演奏。仅由表现相同不能推出技巧相同。

T05-073　一致　演奏按三项合取，缺技巧或缺意愿时表现同为假，缺条件也失败，三项齐才成功，故表现相同未必技巧相同。

T11-051　一致　演奏须三项俱真。不愿、不会、当时受阻都会不演奏，前两种即给出表现相同而技巧不同的实例。

现行回译　另取一刻的演奏，假定有技巧、有意愿、条件允许三项齐备才奏响。会弹却不想弹、想弹却不会、两者都有而条件不许，三种情形都没有演奏。单凭这一次的表现，无法辨明技巧。

**[Read.Husserl.pole](systems/parallel/Husserl.md#pole)**

~~~text
∀ i : Nat, (side i true 0).1 = (side i false 1).1 ∧ (side i true 0).2.1 ≠ (side i false 1).2.1 ∧ (side i true 0).2.1 = (side i true 1).2.1 ∧ (side i true 0).2.2 ≠ (side i true 1).2.2 ∧ (side i true 0).1 ≠ (side (i+1) true 0).1
~~~

所读回译　例中可留同一对象记号改其规定，留同一规定改其给予方式，也可以同规定同方式配不同对象记号。

T04-093　一致　三元组依次比较对象、规定和给予方式。前两组各保留一项而改变另一项，最后一组只将对象编号加一。

T08-090　一致　三组比较依次固定对象改规定、固定规定改方式，再保持规定与方式而把对象编号从 i 改为 i+1。

现行回译　保留对象记号可以改变规定，保留对象和规定又可以改变给予方式。两项规定内容和给予方式相同的记录也可以标给两个对象。

**[Read.Husserl.qualities](systems/parallel/Husserl.md#qualities)**

~~~text
(∀ b n, track b (n+1) = advance (track b n)) ∧ (∀ n, (track true n).1 = (track false n).1 ∧ (track true n).2 ≠ (track false n).2) ∧ ¬(∃ f : (Nat → Bool) → Bool, ∀ u, f (fun n => (track u n).1) = (track u 0).2)
~~~

所读回译　两份记录按同一确定规则延续，每时形态相同、质项有别。给出全部形态记录也找不到一个对两案都能恢复起始质项的函数。

T05-011　一致　同一推进规则保持形态、翻转质项，两案形态全程相同而起始质项不同，故无统一恢复函数。

T07-078　一致　同一推进规则保留第一坐标、翻转第二坐标。两案始终形态相同而质项有别，故整条形态序列也不能识别起始质项。

现行回译　两份记录遵守同一条后继规则。每一刻形态相同、质项有别。只给出形态的全部记录，也没有一个函数能在两案中都找回最初的质项。

**[Read.Husserl.recover](systems/parallel/Husserl.md#recover)**

~~~text
∀ {X : Type} (B I : X → Prop) (R : X → X → X → Prop), (∀ x, B x → I x) → (∀ x y z, I x → I y → R x y z → I z) → (∀ x, Build B R x → I x) ∧ (∃ K A : Bool → Prop, ∃ P Q : Bool → Bool → Bool → Prop, (∀ x, K x) ∧ A true ∧ ¬ A false ∧ Build A P false ∧ ¬ Build A Q false)
~~~

所读回译　若能明见起始项，且每一步从两个已明见的前提按所给联系都能重获明见，任何这样有限构成的结果也可取得。两个记号全留下、起点相同，读者掌握的步骤不同，仍可一人能重作后一项，一人不能。

T04-032　一致　起点明见且二元构造保持明见，故能覆盖所有有限构造。另例两记号都在、起点相同，只有一套步骤能构出后一项。

T09-014　一致　起点及二前提步骤保持明见，覆盖全部有限构造。两记号都在且起点相同，换步骤关系后第二项可构造性有别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (B I : X → Prop) (R : X → X → X → Prop), (∀ x, B x → I x) → (∀ x y z, I x → I y → R x y z → I z) → (∀ x, Build B R x → I x) ∧ (∃ (W S : Nat → Prop) (r : Nat → Nat → Nat → Prop), (∀ i, S i → W i) ∧ S 0 ∧ W 1 ∧ ¬ S 1 ∧ Build W r 2 ∧ ¬ Build S r 2)
~~~

现行回译　起点都能重获明见，每次依规则从两个已明见的前提到结论都能重获明见，则沿任一有限推导都能如此。另取两个书面前提 0 和 1，按同一规则合起来得 2。若能亲自重获的起点只有 0，就能循书面前提推出 2，却无法仅由手里的原初明见重作这条推导。

**[Read.Husserl.response](systems/parallel/Husserl.md#response)**

~~~text
answered (some .refuses) = true ∧ answered (some .counters) = true ∧ ¬(∀ a, answered a = true → a = some .accepts) ∧ ¬(∀ a, a ≠ some .accepts → answered a = false)
~~~

所读回译　拒绝和另提一案都算回应。有回应不足以推出赞同，未表赞同也未必没有回应。

T01-028　一致　拒绝和还价都属于有内容的回应，也都不等于接受，分别足以否定由回应推接受和由未接受推未回应。

T07-081　一致　拒绝和另提方案都是有回应而未赞同的实例，同时反驳有回应必赞同及不赞同便无回应。

现行回译　回绝和另提一案都有回答。于是，即使没有赞同，对方也可以已经给了答复。

**[Read.Husserl.shifting](systems/parallel/Husserl.md#shifting)**

~~~text
∀ w : Nat, (∀ t, ∃ i, ∀ n, t ≤ n → n ≤ t+w → attended w n i) ∧ (∀ i, attended w i i ∧ ∀ n, i < n → ¬attended w n i) ∧ ¬ (∃ i, ∀ n, attended w n i)
~~~

所读回译　第 n 次注意第 n 到第 n＋w 项。任取从 t 到 t＋w 的连续各次，都有一项贯穿其间。每项在与自己同号的那次受到注意，随后退出。没有一项始终受注意。

T02-022　一致　从 t 到 t＋w 的各次都关注第 t＋w 项。每项在同号那次仍在，之后退出，故无永久共同项。

T11-077　一致　每个长度为 w＋1 的连续时段可共取末项 t＋w。各项到同号时仍受注意，之后退出，所以无贯穿全程者。

现行回译　第 n 次注意第 n 到第 n＋w 项。从 t 到 t＋w 的连续各次，都有一项贯穿其间。每项在与自己同号的那次受到注意，随后退出。没有一项始终受注意。

**[Read.Husserl.species](systems/parallel/Husserl.md#species)**

~~~text
∀ {S C : Type} (J : S → C → Prop) (u v : S) (p : C), J u p → ¬J v p → ¬(∃ T : C → Prop, ∀ s q, J s q ↔ T q) ∧ ¬(J v p ∧ ¬J v p) ∧ u ≠ v
~~~

所读回译　同一项有一方承认而另一方不承认，就没有一张去掉判断者的承认记录能原样代表各方。第二方自己并未既承认又不承认。两方不同。

T05-019　一致　分歧针对同一项，排除统一记录，同时保留第二方自身无矛盾以及双方有别两项结论。

T10-040　一致　同一内容在两方记录中真假不同，去掉判断者就不能逐项复原。这也区分两方，并未使第二方自身记录矛盾。

现行回译　同一内容甲承认而乙没有承认，逐项保留两者的答案就得区别甲乙。乙的记录本身没有同时写下承认和不承认。

**[Read.Husserl.stance](systems/parallel/Husserl.md#stance)**

~~~text
∀ b p : Bool, ∀ n : Nat, holding b (some p :: List.replicate n none) = p ∧ holding b (some p :: (List.replicate n none ++ [some (!p)])) ≠ p
~~~

所读回译　一次表态后，不管经历多少个未再表态的位置，按此记法所持仍为那次判断。接上一次相反的判断，原判断便不再是最后所持。

T03-038　一致　holding 遇空位保留先前取值，任意多个空位都不改 p。末尾再表相反判断，所持改为 p 的反值。

T10-061　一致　新判断覆盖先前所持，随后任意多个空位都不改动它。末尾再添相反判断，最终所持便与第一次所判有别。

现行回译　作出一次判断，此后任意多步都没有就同一件事作新决定，所持仍是这次判断。若再接受相反的判断，所持便改变。

**[Read.Husserl.stream](systems/parallel/Husserl.md#stream)**

~~~text
∀ {A : Type} (z : A) (i j : Nat), recede (recede (z,0) i) j = recede (z,0) (i+j) ∧ (recede (z,0) (i+1)).1 = (recede (z,0) i).1 ∧ recede (z,0) (i+1) ≠ recede (z,0) i
~~~

所读回译　已后退 i 步再后退 j 步，同合计的步数相合。多一步保留所指音相，带着退移方式一起看已不同。

T03-015　一致　退移只给第二分量加步数，连退可相加。再退一步时音相不变，含步数的有序对已变。

T12-066　一致　退移只在有序对的第二项上累加步数，先后两次等于步数相加。再多一步第一项不变而整个有序对已变。

现行回译　后退 i 步再后退 j 步，与合计步数相合。再过一步，音相的标记仍旧，连同已退过的步数一并看，记录已有变化。

**[Read.Husserl.tolerance](systems/parallel/Husserl.md#tolerance)**

~~~text
(∀ k : Nat, 0 < k → ∃ i : Nat, ∀ j : Nat, i ≤ j → k < j+1) ∧ ¬(∃ i : Nat, ∀ k : Nat, 0 < k → k < i+1)
~~~

所读回译　令第 j 步误差为1/(j＋1)。对任何正整数 k，此误差终会小于 k 的倒数且此后保持。但没有一个固定步骤能一次低于所有正的这种界。

T02-090　一致　对每个正 k 可取起点使其后 j＋1 恒大于 k，取倒数即得误差界。后半否定同一步适合所有 k。

T12-080　一致　分母都为正，k 小于 j+1 就是误差小于 k 的倒数。起始步可依 k 而定，却没有一步能同时满足所有正整数界。

现行回译　取第 j 步误差为 1/(j＋1)。对任一正整数 k，误差终会小于 1/k，此后保持。可在任何一次指定的步骤上，都还找得到那次误差未达到的界。

**[Read.Husserl.touching](systems/parallel/Husserl.md#touching)**

~~~text
(∀ p, sites .left .glass p ↔ p = .left) ∧ (∀ p, sites .left .right p ↔ p = .left ∨ p = .right) ∧ (∀ p, sites .left .right p ↔ sites .right .left p)
~~~

所读回译　假定只有两手是此人的感觉部位。左手触玻璃，部位只有左手。两手相触，两处皆在内。交换触与被触的位置不改变这份名单。

T01-040　一致　感觉部位取触及两端中能感觉者，玻璃被排除，两手同触则都保留，交换两手不改变结果。

T10-096　一致　部位须参与接触又能感觉，玻璃被排除，左右手均可入列。两手交换次序不改变任一部位是否在列。

现行回译　只把两手列作有感觉的部位。左手触玻璃，部位只有左手。两手相触，两处都在内。互换触与被触的位置，仍是这两处。

**[Read.Kant.answer](systems/parallel/Kant.md#answer)**

~~~text
sincere true true ∧ ¬ accurate false true ∧ ¬ sincere true false ∧ accurate false false ∧ (∀ a b : Bool, (∃ u, sincere b u ∧ accurate a u) ↔ b = a) ∧ (∃ R : Bool → Bool → Prop, R false true ∧ ¬ R true true ∧ R true false ∧ ¬ R false false)
~~~

所读回译　信朋友在家而他实际已离开，答「在」合乎所信却不合实情，答「不在」合乎实情却不合所信。在任一组信念和事实下，有兼合的答复当且仅当信念与事实相符。还可构造两种事态，各只有一种答复有坏结果，两次有坏结果的答复相反。

T05-001　一致　两种答复的诚实性和准确性恰好互换，兼得等价于信念与事实相符，坏结果表也逐格相反。

T10-030　一致　两种答复各只合所信或实情之一，兼合要求信念与事实相同。末项在两种事态下各指定相反的唯一坏答复。

现行回译　信朋友在家而他实际已走，答「在」合乎所信却不合实情，答「不在」合乎实情却不合所信。存在一个兼合两者的答复，当且仅当信念与事实相符。另可构造两种事态，答「在」和答「不在」分别在其中一种事态下有坏结果。

**[Read.Kant.apple](systems/parallel/Kant.md#apple)**

~~~text
∀ {T : Type} (H M U P W : T → Prop) (a b : T), H a → ¬ H b → M a → (M a → M b) → U b → ¬ P b → (∀ i, M i → U i → ¬ P i → W i) → a ≠ b ∧ W b ∧ ¬ (∀ i, M i ↔ H i) ∧ ¬ (∀ i, W i → H i)
~~~

所读回译　甲时在手，乙时不在手。给定原有权利延续、乙时他人未经同意使用，依侵害标准两时有别，乙时已有侵害。权利与持有不同延，受此侵害也不以当下持有为必要。

T03-042　一致　持有从有到无，故两时有别。乙时权利仍在且遇未经许可的使用，既见权利与持有不同延，也见侵害可发生于未持有时。

T10-073　一致　在手与否区分两时。乙时仍有权利且他人未经同意使用，构成侵害，故权利与持有外延不同，侵害也不要求当时持有。

现行回译　甲时拿着，乙时没有拿着，两个时刻有别。若原有权利延续到乙时，且他人在乙时未经许可使用，依所给标准就有侵害。权利和手中持有的范围因而有别，受此侵害也不以当下持有为条件。

**[Read.Kant.arrears](systems/parallel/Kant.md#arrears)**

~~~text
∀ f g : Nat → Nat, ∀ q : Nat, 0 < q → (∀ i, f i ≤ g i) → (∀ n, extra f g n = 0) ∧ ¬ (∃ n, q ≤ extra f g n) ∧ (∀ n, extra f g n < q)
~~~

所读回译　每期所做都不超过当期所当做的，把各期超出部分相加，到任何有限期都为零。给定正数的旧欠，没有哪一期结余够用。

T04-048　一致　自然数减法使逐期未超额时每项贡献都为零。任一有限期的和既然为零，就始终小于给定正欠额。

T09-082　一致　逐期只累加超过应做量的部分，每期均未超过则所有前段和为零，既无一期够偿还正数旧欠，也即每期都不足。

现行回译　每期所做都不超过当期应做的，把各期超出部分相加，到任何有限期总和都为零。只要旧欠为正，无论到哪一期，结余都小于旧欠。

**[Read.Kant.assent](systems/parallel/Kant.md#assent)**

~~~text
∀ S O A : Prop, ¬ (opines S O A ∧ believes S O A) ∧ ¬ ((opines S O A ∨ believes S O A) ∧ knows S O) ∧ ((opines S O A ∨ believes S O A ∨ knows S O) ↔ (¬ O ∧ A) ∨ (S ∧ O)) ∧ ¬ (opines True False False ∨ believes True False False ∨ knows True False)
~~~

所读回译　意见、信念与知识互斥。落在其中一类，恰好是客观不足而意识到相关不足，或主观客观都充足。主观充足、客观不足且未意识到这一点的情形不在这三类里。

T05-029　一致　三类两两不相容，覆盖范围正是客观不足且自知或主客观皆足，另列的未自知情形确被排除。

T08-031　一致　前两类依主观充足与否分开，都要求客观不足且自觉。知识要求两面充足，列出的未自觉情形三者皆无。

现行回译　意见、信和知识互相排斥。三者能覆盖的情形，恰好是客观不足且本人意识到相应的不足，或主观和客观都充分。让三项条件自由组合，就还有一例主观充分、客观不足而本人未察觉。

**[Read.Kant.bells](systems/parallel/Kant.md#bells)**

~~~text
(∀ r a b : Bool, ¬ (a ∧ b) → (reports r a b = (true,true) ↔ r = true)) ∧ reports false true true = reports true false false ∧ ¬ (∀ r a b : Bool, reports r a b = (true,true) → r = true)
~~~

所读回译　设真响两人必闻，无钟声时各有可能误听。若两人不会一同误听，两人都报告听见当且仅当钟真响了。若容许一同误听，两人误听和真响而两人没误听给出相同的肯定报告，凭这份报告便不能断定钟一定响过。

T06-053　一致　排除同时误听时双肯定报告与真响互推。无钟声而同时误听又能复制真响且无人误听的报告，破坏全称推断。

T12-057　一致　真响使两份报告都肯定。排除共同误听时还可反推真响，允许共同误听后，无声与真响两例给出同一对报告。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {I : Type} (D Q E : I → Prop), (∀ i, D i → Q i → E i) → (∃ i, D i ∧ Q i) → ∃ i, D i ∧ Q i ∧ E i
~~~

现行回译　若在辨不清响声来历而须问旁人时，判断就用到了他人的检验，又确有一回辨不清而须查问的情形，那么这一回感官判断便须借助他人的检验。

**[Read.Kant.claims](systems/parallel/Kant.md#claims)**

~~~text
∃ R : Bool → Bool → Prop, (∀ x, ∃ d, R x d) ∧ (∀ d, ∃ x, R x d) ∧ (∀ d x y, R x d → R y d → x = y) ∧ ¬ (∃ d, ∀ x, R x d)
~~~

所读回译　有两项竞争的主张，每项各有相符的可能裁定，每一裁定只容一项，没有兼容两项的裁定。

T05-020　一致　每项有裁定，每一裁定恰容一项，且无裁定同时容纳两项，两个方向的存在条件俱在。

T11-003　一致　主张与裁定各有两项，双方都能配上，每种裁定至多配一项，因而无共同裁定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (H O R P : A → Prop) (D M : A → A → Prop), (∀ x, H x → ¬ O x → R x → P x) → (∀ x y, P x → R x → ¬ R y → D y x → M x y) → ∀ a, H a → ¬ O a → R a → P a ∧ ∀ b, ¬ R b → D b a → M a b
~~~

现行回译　固定一件东西。若实占者没有遇到相抵的较早占有，又愿进入公共状态，其占有就有法权上的推定。若有此推定且愿进入公共状态者能抵御拒绝进入者的干扰，那么具备起初三项条件的实占者就既享有推定，也能抵御这些干扰。

**[Read.Kant.filings](systems/parallel/Kant.md#filings)**

~~~text
∀ {W : Type} (S C : W → Prop), (∀ i, C i → S i) → ∀ u, S u → ((∀ i, S i → C i) → C u) ∧ ((∀ i, S i ↔ C i) ↔ ¬ ∃ i, S i ∧ ¬ C i) ∧ (∃ s c : Bool → Prop, (∀ i, c i → s i) ∧ s true ∧ ¬ c true ∧ c false)
~~~

所读回译　设有该物便有迹象，现有迹象。若另有反向规则便可断定有该物。要得双向关系等于排除有迹象而无该物的一切情形。原来的一向容有反例。

T02-010　有差异　末句只说单向规则容许误报。公式另要求 c false，即反例中还有一处确有该物，排除了该物处处缺席。

T12-088　有差异　末项还要求另一情形确有该物，因而也有迹象。中文只说单向规则容许反例，漏掉了同一模型中的这个正例。

现行回译　先给出有该物就有迹象。若再有见此迹象就有该物的规则，眼下见到迹象就能判定有该物。双向规则成立恰好要求排除一切有迹象而无该物的场合。只给原来的方向，则可以一处有该物，另一处只有迹象。

**[Read.Kant.filling](systems/parallel/Kant.md#filling)**

~~~text
∀ n : Nat, 0 < n → ∃ u v w : Bool → Nat, (∀ i, u i = n ∧ 0 < u i ∧ u i < v i) ∧ (∃ i, w i = 0) ∧ load w = load u ∧ load u < load v ∧ ¬ (∀ z : Bool → Nat, load z < load v → ∃ i, z i = 0)
~~~

所读回译　对任一正整数 n，可安排三份两格的读数。第一份每格都为 n。第二份每格都更大，总量也更大。第三份至少有一格为零，总量却等于第一份。因而总量小于第二份的读数中，有的没有空格。

T05-082　一致　第一份两格均为正且逐格小于第二份，第三份有空格但与第一份同总量，第一份即可反驳必有空格。

T07-055　一致　第一份两格均为正数 n，总量小于第二份，已反驳总量较小必有空格。第三份有空格却与第一份总量相等。

现行回译　任取一个正整数 n。把三份材料各分两格，第一份每格读数都是 n，第二份每格都更大，总量也更大。第三份有一格为零，总量却同第一份相等。总量小于第二份时，仍能两格读数都大于零。

**[Read.Kant.franchise](systems/parallel/Kant.md#franchise)**

~~~text
∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∀ x y, R x y → C x → C y) → (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x
~~~

所读回译　若取得资格的各条途径都保持某类身份，已有该类消极公民，且每个消极公民都有途径取得积极资格，则不可能一概排除该类人成为积极公民。

T03-029　一致　从该类中已有的消极公民出发，沿途取得积极资格时仍保有该类身份，足以反驳一概排除。

T09-077　一致　从已有的该类消极公民沿途径取得积极资格，身份保持保证终点仍属该类，给出反驳一概排除所需的实例。

现行回译　若某一类中已有消极公民，每个消极公民都有取得积极资格的途径，而这种途径又保留原先的类别身份，就不可能一概排除这类人成为积极公民。

**[Read.Kant.loan](systems/parallel/Kant.md#loan)**

~~~text
∀ {X : Type} (T G : X → Prop), (∀ x, G x → T x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)
~~~

所读回译　若凭此话取得借款需要对方信以为诺，听者全不信便不能借此取得借款。若已经这样借到，便非无人信。仅靠这一必要条件还容许有人相信而出借。

T04-009　一致　借款若成功，必有听者信以为诺，故无人信便无法借得。单元素例子表明该条件容许有人信诺并出借。

T10-048　一致　借到必有人相信，因而无人信就不能借到。末项在单元素域给出满足必要条件又确实借到的情形。

现行回译　若用这句话借到钱须有人信以为诺，那么听者一概不信时，就没有人能用这个方法借到钱。若已有这样借成的例子，便不能说无人信以为诺。只给这个必要条件，仍能让一个场合既有信任又有借款。

**[Read.Kant.markedReflection](systems/parallel/Kant.md#markedreflection)**

~~~text
∀ s : Mark → Point, distances (reflected s) = distances s ∧ oriented (reflected s) = -oriented s ∧ (oriented s ≠ 0 → ¬ ∃ motion : Point → Point, (∀ t, oriented (motion ∘ t) = oriented t) ∧ motion ∘ s = reflected s)
~~~

所读回译　任取四个有标记的整点。将第三坐标取相反数，所有距离的平方都不变，六倍有向体积则换号。若原数非零，不存在保持每组标记有向体积的变换把这一组逐点送到镜像。

T03-086　一致　第三坐标取反保持各对距离平方，六倍有向体积取反。原值非零时，普遍保持有向体积的变换无法逐点给出镜像。

T10-088　一致　反射使第三坐标换号，保持各距离平方而反转有向体积的符号。原值非零时，保持每组有向体积的变换不能实现此映射。

现行回译　把四点的第三坐标都取反，任意两点间的距离平方不变，四面体的六倍有向体积变号。若原数非零，就没有保持每组点的有向体积的变换能把原来四点逐一送到它们的镜像。

**[Read.Kant.mechanism](systems/parallel/Kant.md#mechanism)**

~~~text
∀ {X : Type} (M S F : X → Prop), (∀ x, M x) → (∃ x, ¬ S x) → (∀ x, ¬ S x → F x) → (∃ x, M x ∧ F x ∧ ¬ S x) ∧ ¬ (∀ x, M x → S x) ∧ ¬ (∃ p : X → Prop, (∀ x, p x) ∧ ∃ x, ¬ p x)
~~~

所读回译　处处应追查机械作用，有产物单靠这种考察对我们不够，凡有这种不足需借目的反思。则至少一例同需两种考察。若把两句都改成对同一谓词的全称肯定与特称否定，就不能同立。

T06-032　一致　单靠机械考察不够的产物也须追查机械作用，且须目的反思，故机械考察并非总够用。末句排除对同一谓词全称肯定又特称否定。

T09-033　一致　处处需机械考察而有一例单靠它不够，该例还需目的反思，亦反驳适用即足够。末项排除同一谓词既普遍成立又有反例。

现行回译　若一切产物都应从机械作用去研究，其中有些单靠这种研究不足以评判，并且遇到这样的不足便须诉诸目的因，就有同一产物需要两种考察。处处应追查机械作用，不能推出这样做处处足够。若全称肯定与特称否定针对同一个谓词，它们就不能同时成立。

**[Read.Kant.membership](systems/parallel/Kant.md#membership)**

~~~text
∀ {C : Type} (D F K : C → Prop), (∀ x, K x → ¬ F x) → ∀ u, K u → D u → (∃ c, D c ∧ ¬ F c) ∧ ¬ (∀ c, D c → F c) ∧ ¬ (∀ c, ¬ F c → ¬ D c)
~~~

所读回译　在不抵触公民义务的这些场合中，政治权力无权强制此种伦理参与。若其中有一项确属伦理义务，便不能从义务推出可强制，也不能从不可强制推出没有义务。

T03-076　一致　给定场合既属伦理义务又不可强制，它同时反驳义务必能强制和不能强制便无义务这两个全称句。

T10-064　一致　同一项 u 既属不抵触的场合又是伦理义务，因而有义务却不可强制，正好同时反驳了两个方向的普遍推断。

现行回译　在不抵触公民义务的场合，设国家不得强制这种参与。其中若有一项努力确属伦理义务，那么就存在一项国家不得强制履行的伦理义务。不能从有义务就推出可强制，也不能由不可强制推出没有义务。

**[Read.Kant.mirror](systems/parallel/Kant.md#mirror)**

~~~text
(∀ a b, distances (frame 3) a b = distances (frame (-3)) a b) ∧ oriented (frame 3) = 6 ∧ oriented (frame (-3)) = -6 ∧ ¬ ∃ f : (Mark → Mark → Int) → Int, ∀ s, f (distances s) = oriented s
~~~

所读回译　两组各有四个标记的点，两两距离的平方全相同，三个向量的行列式分别为六和负六。不存在只据这张表就能对一切配置给出该行列式的函数。

T03-017　一致　四个标记的距离平方矩阵相同，有向行列式为 6 和 −6，故同一张表不能普遍决定行列式。

T12-023　一致　四个标记逐对比较距离平方时反射不改表值，却使行列式由六变成负六，故同一张表不能决定所有配置的定向值。

现行回译　用四个标记规定一组点。将第四点的高度从三变成负三，两两距离的平方全相同，三个向量的行列式却分别为六和负六。没有一个函数能只凭距离表对每组点都算出这个行列式。

**[Read.Kant.missing](systems/parallel/Kant.md#missing)**

~~~text
∀ {X : Type} (Q P : X → Prop) (i : X), Q i → ¬ P i → (∀ j, j ≠ i → (Q j ↔ P j)) → ¬ fitsPlan Q P ∧ (∀ j, Q j ∧ ¬ P j ↔ j = i) ∧ (∀ k, fitsPlan Q (fun j => P j ∨ j = k) ↔ k = i)
~~~

所读回译　先知全图，规定的位置只有一处空缺，其余逐项正合。现有部分不合全图，缺项恰为该处，添一项能补全也只可能添这一项。

T04-022　一致　除指定处外全图与现有部分逐项相同。该处应有而无，故现状不合，补入的位置恰为该处时才完全相合。

T09-031　一致　指定位置应有而未有，别处逐点相合。全图因而未满足，唯一缺处与单次补全时唯一可添的位置都是该处。

现行回译　给定应有各项和已有各项。若应有的 i 缺失，其余各项都相合，则现有部分不合要求，缺项只有 i。只添一项要恰好补全，所添的只能是 i，添上 i 也的确能补全。

**[Read.Kant.noumenon](systems/parallel/Kant.md#noumenon)**

~~~text
∃ S G T : Bool → Prop, (∀ x, G x → ¬ S x) ∧ (∀ x, G x → T x) ∧ (∃ x, T x ∧ ¬ S x) ∧ (∃ x, S x) ∧ ¬ (∃ x, G x)
~~~

所读回译　可以安排两个例子，使凡以另一方式给出的都可想且未按感性规定。其中一例可想而未按感性规定，另一例按感性规定，两例都没有以另一方式给出。

T02-024　一致　可想而未按感性规定者与按感性规定者分占两例。两例都无另一种给予，关于它的两条蕴涵仍成立。

T10-015　一致　可想却不受感性规定与受感性规定的见证必是两例。两例都不满足 G，仍符合对所有 G 的两项要求。

现行回译　可列出两种描述。一种可想而没有按感性方式规定，另一种按感性方式规定。要求凡经智性直观给出的都可想且未按感性方式规定，这些条件仍容许两种描述都没有经智性直观给出对象。

**[Read.Kant.observed](systems/parallel/Kant.md#observed)**

~~~text
∀ {T : Type} (A O : T → Prop), (∀ i, A i → ¬ O i) → ∀ t, A t → ∃ f g : T → Nat, (∀ i, O i → f i = g i) ∧ f t ≠ g t ∧ (∀ i, A i → f i < g i) ∧ ¬ (∀ i, A i → O i)
~~~

所读回译　若动机发动时无自观，且有发动的一刻，便有两种记录在所有自观时刻相同，恰在那一刻能有差别，乃至在全部发动时刻都高低有别。自观未覆盖所有发动时刻。

T04-005　一致　两份记录在自观时相同，在每个发动时刻第一份都低于第二份。任取这样的时刻，也就见证自观未覆盖全部发动。

T12-068　一致　指定时刻的差异还推广到所有发动时刻，前一记录都低于后一记录。自观时两者却相同，故自观未覆盖全部发动时刻。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (A O : T → Prop), (∀ t, A t → ¬ O t) → (∃ t, A t) → (∀ t, O t → ¬ A t) ∧ ∃ t, A t ∧ ¬ O t
~~~

现行回译　在这里所谈的情动中，若动因发动时人并未观察自己，且确有动因发动的时候，那么人观察自己时动因并未发动，也确有动因正在起作用而没有自我观察的时刻。

**[Read.Kant.opposed](systems/parallel/Kant.md#opposed)**

~~~text
∀ m : Int, 0 < m → m ≠ 0 ∧ -m ≠ 0 ∧ m + (-m) = (0:Int)+0 ∧ ¬ (∀ a b : Int, a+b = 0 → a = 0 ∧ b = 0) ∧ ¬ (∃ P : Prop, P ∧ ¬ P)
~~~

所读回译　正量与它的负值都不为零，和却同两零之和一样。和为零推不出两项都为零。一个命题与它的否定则不能同真。

T06-056　一致　正数及其相反数均非零而和为零，足以否定两项必全为零。末项还单独排除了命题与其否定同真。

T07-024　一致　正量与其相反数给出两项非零而和为零的反例。末项另行排除了命题与其否定同真的可能。

现行回译　一个正量和它的负值都不为零，和却等于两个零的和。于是相加得零不能推出每一项都是零。一个命题和它的否定则不能同时为真。

**[Read.Kant.physics](systems/parallel/Kant.md#physics)**

~~~text
∀ {L : Type} (B : Nat → L → Prop) (E A : L → Prop), (∀ p, E p → ¬ A p) → ∀ n p, E p → B n p → ¬ B (n+1) p → (∃ q, B n q ∧ ¬ A q) ∧ ¬ (∀ q, B n q → A q) ∧ ¬ (∃ D : L → Prop, ∀ i q, B i q ↔ D q)
~~~

所读回译　设纯靠经验的法则不靠先天来源。一条这样的法则本轮作依据，下轮撤下。本轮作依据的有非先天者，也没有一份固定清单恰是各轮全部依据。

T03-088　一致　该法则本轮在列且不属先天，足以反驳本轮依据全属先天。下轮退出又排除了各轮共用同一份准确清单。

T11-020　一致　本轮的经验法则即为非先天见证，也排除本轮全属先天。下一轮撤下这一条又排除了固定清单。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {L I : Type} (B : I → L → Prop) (E P : L → Prop), (∀ p, E p → ¬ P p) → ∀ i p, E p → B i p → (∃ q, B i q ∧ E q ∧ ¬ P q) ∧ ¬ (∀ q, B i q → P q)
~~~

现行回译　若纯由经验得知的法则就其来源而言都非先天，又有一条这样的法则用作某次研究的前提，则该研究的前提中有纯出经验的一条，因而不能说它所依据的法则都出自先天。

**[Read.Kant.portion](systems/parallel/Kant.md#portion)**

~~~text
∃ d g : Nat → Nat, (∀ a b, d a < d b ↔ g a < g b) ∧ d 0 = g 0 ∧ d 1 = g 1 ∧ (∀ i, 1 < i → d i ≠ g i) ∧ ¬ (∃ k : Nat, ∀ i, g i = k * d i)
~~~

所读回译　应得与实得的序完全相同，前两项也对得上。此后可以项项不同，且没有统一的自然数倍数可换算。

T05-007　一致　严格次序逐对相同，序号零和一处应得与实得分别相等，此后逐项有别，也没有全列通用的倍数。

T07-042　一致　任两项严格次序双向一致，编号零和一各自相等，以后每一项均不相等，另排除一个自然数倍数通用于全部编号。

现行回译　可把应得和实得分别列成两列自然数。任取两项，按应得和按实得排出的严格次序都一样。头两项的数值也相等，往后却项项有差，没有一个固定的自然数倍数可以换算两列。

**[Read.Kant.priority](systems/parallel/Kant.md#priority)**

~~~text
∀ {X : Type} (S L G : X → Prop), (∀ x, S x → G x → L x) → (∀ x, S x → (preferred (L x) (G x) true ↔ preferred (L x) (G x) false)) ∧ ((∀ x, preferred (L x) (G x) true ↔ preferred (L x) (G x) false) ↔ ∀ x, G x → L x)
~~~

所读回译　在逐利选择中，一条规则要求有利可图且合乎道德法则，另一条只要求有利可图。若所见的有利行为都合乎法则，两规则在所见范围内判断相同。两条规则在所有场合都相同，当且仅当凡有利的行为都合乎法则。

T01-048　一致　两条规则判定相同正要求有利就合乎法则。前提保证这一点在所见范围成立，全域相同另有全域条件。

T08-065　一致　两条规则分别要求合规且获利、只获利，分歧恰在获利却违规之处，所见与全域的限定均对应。

现行回译　只考察追求利益的选择。一条规则要求有利可图且合乎道德法则，另一条只要求有利可图。若所见的有利行为都合乎法则，两规则对见过的行为判断相同。两规则在所有场合都给出相同判断，恰好要求一切有利行为都合乎法则。

**[Read.Kant.species](systems/parallel/Kant.md#species)**

~~~text
∀ {X : Type} (K S : X → Prop) (a b : X), S a → K a → ¬ S b → K b → ∃ P : X → Prop, (∀ x, P x → K x) ∧ P a ∧ (∀ x, S x → (K x ↔ P x)) ∧ ¬ P b ∧ ¬ (∀ x, K x → P x)
~~~

所读回译　若一类中有已查的甲和未查的乙，能取一真子类含甲而不含乙，在已查范围内外延却不变。

T05-061　一致　子类包含甲、排除同属原类的乙而为真子类，已查的每一项则与原类成员资格等价。

T08-086　一致　子类处处包含于原类，在已查处与原类相符。已查甲仍在其中，未查乙被排除，故包含关系严格。

现行回译　若同一类中有已查的甲和未查的乙，就有一个包含甲而不含乙的真子类。对所有查过的对象，按原类和按这个子类归类得到的结果都一样。

**[Read.Kant.spectators](systems/parallel/Kant.md#spectators)**

~~~text
∃ W S : Bool × Bool → Prop, (∀ w s : Bool, W (w,s) ↔ w = true) ∧ (∀ w s : Bool, S (w,s) ↔ s = true) ∧ (∀ w : Bool, ∃ i, S i ∧ (W i ↔ w = true)) ∧ ¬ (∃ f : Prop → Prop, ∀ i, S i ↔ f (W i))
~~~

所读回译　存在一个四格模型，第一位为真表示革命成功，第二位为真表示观者表现出无私的同情。革命无论成败都可伴有这种反应，也都可不伴有。给定成败仍不足以决定观者的反应。

T05-081　一致　两个谓词分别读两个独立布尔位，固定成败后同情位仍可真可假，故无法只靠成败恢复反应。

T08-014　一致　两个谓词分别读取第一位和第二位，固定成败后第二位仍可真可假，故不能只由第一位决定反应。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (G D C M P : E → Prop), (∀ e, G e → C e) → (∀ e, D e → M e) → (∀ e, C e → M e → P e) → ∀ e, G e → D e → C e ∧ M e ∧ P e
~~~

现行回译　就观众公开表示同情这类事而言，若同情的普遍性指示人类整体的一种性格，无私性指示道德禀赋，而人类这样的道德表现自身已是进步，那么一次既普遍又无私的同情就同时显示前两项，并已是进步。

**[Read.Kant.sun](systems/parallel/Kant.md#sun)**

~~~text
∀ n : Nat, ∃ L W V : Nat → Prop, (∀ i, i ≤ n → L i ∧ W i ∧ V i) ∧ (∀ i, L i → W i) ∧ ¬ (∀ i, L i → V i)
~~~

所读回译　任给截止编号 n，都能造出两种续法。两者从第 0 次到第 n 次都有光照、有升温。一种以后也逢光就升温，另一种至少有一次未如此。

T04-033　一致　截止编号先给定，共用的光照序列和两种升温记录在该段全真。第一种始终逢光升温，第二种的反例只能出现在此后。

T12-032　一致　对每一个截止点，两种续法共用光照序列，直到该点均有光照和升温。第二种有光而未升温的反例只能在以后。

现行回译　任取截止编号 n，都能排出两种记录。从第 0 次到第 n 次，两种记录都是有光照也有升温。一种以后仍是逢照必暖，另一种至少有一次光照时并未升温。

**[Read.Kant.tribunal](systems/parallel/Kant.md#tribunal)**

~~~text
∀ {H : Type} (h : H), ∃ a : Office → H, a .judge = h ∧ a .defendant = h ∧ Office.judge ≠ Office.defendant ∧ ¬ (∀ r s, a r = a s → r = s)
~~~

所读回译　可由同一人表象法官和被告两个位置，主持这场内在活动的是同一人，推不出所表象的位置相同。

T04-071　一致　法官与被告是两个不同位置，却都能指派给给定的同一人。这就反驳了由人相同推回位置相同的全称式。

T10-068　一致　对给定的 h，可把两个相异职位都指派给 h。职位到人的对应并非单射，因而人相同不能推出职位相同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {H P : Type} (h : Office → H) (r : Office → P), h .judge = h .defendant → ∀ L : Prop, (r .judge = r .defendant → L) → ¬ L → h .judge = h .defendant ∧ r .judge ≠ r .defendant
~~~

现行回译　内心的审判都在同一人心中进行。若把法官和被告表象为同一人格，控告者就会每次败诉。若这场审判须排除控告者每次都败诉，就能在保留同一人进行内心活动的同时断定所表象的两个人格有别。

**[Read.Kant.typus](systems/parallel/Kant.md#typus)**

~~~text
∀ {A : Type} (i j : A), i ≠ j → ∃ d : A → Prop, d i ∧ ¬ d j ∧ spared j d ∧ ¬ spared j (fun _ => True) ∧ (∀ p : A → Prop, spared j p → (∀ a, p a) → False)
~~~

所读回译　有别于乙的甲可以遇到拒助，乙却没有。普遍拒助不能使乙幸免，凡使乙幸免的安排均非处处拒助。

T02-082　一致　拒助安排可只拒甲而让乙幸免。普遍拒助必包括乙，因而任一使乙幸免的安排都不能普遍拒助。

T11-087　一致　一种安排对甲拒助而乙幸免。对所有人拒助必包含乙，故任何让乙幸免的安排都不能普遍拒助。

现行回译　取不同的两次求助，甲次受到拒绝，乙次可以没有。若处处都拒绝，乙次也躲不过去。反过来，凡在乙次没有拒绝的安排，都不能是处处拒绝。

**[Read.Kant.visit](systems/parallel/Kant.md#visit)**

~~~text
∃ S N B H C G : Bool → Prop, (∀ x, S x → N x ∧ B x) ∧ (∀ x, ¬ H x) ∧ (∀ x, G x → C x) ∧ S true ∧ ¬ G true ∧ ¬ S false ∧ ¬ N false ∧ B false ∧ (∀ x, N x → S x)
~~~

所读回译　取两个和平来访的场合。两种解释都禁敌意，都在遣离无毁灭之险时许可遣离，都把特别约定列为取得同住请求权的必要条件。安全的一例没有该请求权。在有险的一例，窄解不许可，宽解却许可，窄解还把安全当作必要条件。

T02-020　一致　安全时两解都许可，遇险时仅宽解许可。禁敌意、请求权须有约定、安全例无此权及窄解的反向条件均在。

T09-034　一致　两解均许可安全遣离，两例都禁敌意，同住请求权须有约定。安全例无此权，有险例只有宽解许可，窄解要求安全。

现行回译　取两个和平来访的场合。两种解释都禁止敌意，都在遣离不会使来者毁灭时许可遣离，也都要求有特别约定才能主张成为同住者。安全的一例没有这种请求权。有险的一例，一种解释不许遣离，另一种却仍许可。前一种还要求凡准许遣离就必须没有这种危险。

**[Read.Leibniz.appraisers](systems/parallel/Leibniz.md#appraisers)**

~~~text
∀ v : Nat, (3*v = 1000+1400+1500 ↔ v = 1300) ∧ (4*v = 1000+1400+1500+1000 → v ≠ 1300) ∧ (4*1225 = (1000+1400+1500+1000 : Nat))
~~~

所读回译　原三项等权平均恰为一千三百。把第一项再算一次，所得不可能仍是一千三百，一千二百二十五满足新等式。

T01-018　一致　三项和为三千九百，重计首项后为四千九百，后者恰为一千二百二十五的四倍，排除原均值。

T08-030　一致　三项合计 3900，重计首项后合计 4900，四倍 1225 恰好满足新式，四倍 1300 则不满足。

现行回译　三个估价为一千、一千四百和一千五百埃居，等权平均恰为一千三百。把第一项多计一次，新平均不会仍是一千三百，一千二百二十五满足新等式。

**[Read.Leibniz.assignable](systems/parallel/Leibniz.md#assignable)**

~~~text
(∀ k : Nat, 0 < k → ∃ n : Nat, 0 < n ∧ 1*k < 1*n) ∧ ¬ (∃ n : Nat, 0 < n ∧ ∀ k : Nat, 0 < k → 1*k < 1*n)
~~~

所读回译　对每个正整数 k，可另找正整数 n 让 1/n 小于 1/k，却找不到同一个正整数 n 对所有这些界都奏效。

T04-050　一致　正分母下交叉相乘把倒数比较化为k小于n。先给k再找n可行，先固定n再要求适用于所有k则不可行。

T11-050　一致　分母均为正，交叉相乘即得 k＜n。逐个 k 能找到更大的 n，不能统一取一个 n 超过所有 k。

现行回译　每给一个正整数 k，都找得到正整数 n 使 1/n 小于 1/k。却没有同一个正整数 n 能对所有正整数 k 满足这一要求。

**[Read.Leibniz.bearers](systems/parallel/Leibniz.md#bearers)**

~~~text
∃ (S : Bool → Nat) (B : Bool → Prop), S false = S true ∧ B true ∧ ¬ B false ∧ ¬ ∃ P : Nat → Prop, ∀ i, B i ↔ P (S i)
~~~

所读回译　两个位置可同属一个实体，只有一处持某信念。要从一个只看实体的谓词恢复这两处的信念就办不到。

T05-050　一致　同一实体在两位置分别有和没有该信念，任何只读实体的谓词都会给相同答案。

T12-051　一致　两个位置的实体编号相同，信念却一真一假。任一实体谓词在同一编号上只能取同一个真值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S : Type} (P Q : S → Prop) (a b : S), P a → Q b → (∀ s, ¬ (P s ∧ Q s)) → a ≠ b
~~~

现行回译　甲相信这一内容，乙相信相反的内容。若两项信念不能同属一个主体，那么甲乙是不同的主体。

**[Read.Leibniz.connectedGoods](systems/parallel/Leibniz.md#connectedgoods)**

~~~text
∃ (C : Nat → Nat → Prop) (u v : Nat), C u v ∧ (∀ x y, C x y → x+y ≤ u+v) ∧ (∃ x y, C x y ∧ u < x) ∧ (∀ x y, C x y → u < x → y < v)
~~~

所读回译　有一种可行组合的安排，使某对取到总和上界，第一项仍能改善，但凡改善第一项的可行组合，第二项都会变差。

T06-073　一致　取到总和上界的组合本身可行，另有第一项较大的可行组合，并且凡第一项较大者第二项都较小。

T08-022　一致　上界由可行的 (u,v) 取到，另有第一项超过 u 的可行点，所有这类点第二项均低于 v。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (C E G : W → Prop) (a : W), E a → G a → (∀ w, C w → G w → E w) → ∀ w, C w → ¬ E w → w ≠ a ∧ G a ∧ ¬ G w
~~~

现行回译　某项恶和某项善都在现实世界出现。若在所考察的情形中，没有这项恶便得不到这项善，那么其中任何没有这项恶的世界都异于现实世界，也都缺少现实世界里这项善。

**[Read.Leibniz.copies](systems/parallel/Leibniz.md#copies)**

~~~text
∀ {W : Type} (O : W → Bool) (C : Nat → W → Bool), (∀ i x, C i x = O x) → ∀ x y, O x = O y ↔ ∀ i, C i x = C i y
~~~

所读回译　每份抄件逐处同原件相符，则两种情形能否由全体抄件分辨，恰同能否由原件分辨。

T06-064　一致　抄件逐处忠实使原件同值与所有抄件同值互推。将两边同时取否定，就得到中文的可分辨性说法。

T11-028　一致　原件同判等价于所有抄件同判。取反即原件能分辨等价于至少一份抄件能分辨。

现行回译　设每份抄件在每种情形下对所考事实的记载都同原件相符。原件不能分辨两种情形，当且仅当每一份抄件也都不能分辨它们。

**[Read.Leibniz.dice](systems/parallel/Leibniz.md#dice)**

~~~text
throws.length = 36 ∧ unordered 7 = [(1,6),(2,5),(3,4)] ∧ unordered 9 = [(3,6),(4,5)] ∧ (hits 7).length = 6 ∧ (hits 9).length = 4 ∧ 3*(hits 9).length = 2*(hits 7).length ∧ (unordered 6).length = (unordered 7).length ∧ (hits 6).length = 5
~~~

所读回译　两骰共三十六个有序结果。七点的无序组合为（一，六）、（二，五）、（三，四），九点的为（三，六）、（四，五）。计次序则七点占六个，九点占四个，比例仍是三比二。六点的无序组合与七点同为三组，计次序只有五个。

T05-097　一致　两骰有序共三十六项，七和九的无序列表及有序六比四都吻合，六点同有三组却只占五个次序。

T11-062　一致　三十六种有序结果中，七点六种、九点四种，无序各三组、两组。六点三组中有双三，故计序只五种。

现行回译　两骰共三十六个有序结果。七点的三组为一与六、二与五、三与四，九点的两组为三与六、四与五。计次序则有六次和四次，比例仍是三比二。六点也有三组，计次序却只有五次。

**[Read.Leibniz.doubles](systems/parallel/Leibniz.md#doubles)**

~~~text
(∀ i j : Nat, 2*i = 2*j → i = j) ∧ (∀ i : Nat, 0 < i → 2*i ≠ 1) ∧ (∀ n y : Nat, ((∃ i, 0 < i ∧ y = 2*i) ∧ y ≤ 2*n) ↔ ∃ i, 0 < i ∧ i ≤ n ∧ y = 2*i) ∧ ∀ n : Nat, 0 < n → n < 2*n
~~~

所读回译　加倍不会合并不同项，正数的二倍取不到一。到二倍 n 为止的正偶数恰是到 n 为止各正数的二倍，n 为正时这两个上界不同。

T03-057　一致　加倍保持单射且正数加倍避开一。正偶数不超过 2n 恰对应原数从一至 n，正 n 又严格小于其二倍。

T11-083　一致　加倍是单射，正数加倍不能等于一。截到 2n 的正偶数正对应一至 n，正 n 时 n＜2n 给出上界之别。

现行回译　加倍不会把不同的数变成同一个数，也取不到一。到 2n 为止的正偶数恰是到 n 为止各正整数的二倍。只要 n 为正，2n 就大于 n。

**[Read.Leibniz.drum](systems/parallel/Leibniz.md#drum)**

~~~text
∃ (H : Bool → Prop) (d : Bool), H false ∧ ¬ H true ∧ H d ∧ (H d ↔ H false) ∧ (∃ a, ¬ H a) ∧ d ≠ true
~~~

所读回译　不击鼓便遇害，击鼓则能避免。可安排邻人没有击鼓，遇害如旧，同时有一种做法足以避免。

T01-035　一致　实际动作被限定为不击鼓，结果仍是遇害。击鼓时不遇害，提供了能避免遇害的另一动作。

T11-071　一致　不击鼓与击鼓分别对应遇害和幸免，所取做法 d 不是击鼓，故仍然遇害，且有可避免的另一做法。

现行回译　可以安排一个场合，不击鼓会遇害，击鼓则能避免。邻人实际没有击鼓，祸患照旧发生，另有一种做法足以使人免祸。

**[Read.Leibniz.garden](systems/parallel/Leibniz.md#garden)**

~~~text
∀ n : Nat, ∃ (f g : Nat → Nat), (∀ i, i ≤ n → f i = g i) ∧ (∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) ∧ (∀ i j, f i = f j → i = j) ∧ (∃ i j, n < i ∧ n < j ∧ i ≠ j ∧ g i = g j)
~~~

所读回译　任给已查到的编号，可以有两张表，已查部分逐项相同，在那一段不同个体对应不同值。第一张处处如此，第二张却在已查部分之外给两个不同个体相同的值。

T03-041　一致　两表在含 n 的初段同值且单射。第一表全域单射，第二表却把两个均大于 n 的不同编号映到同一值。

T08-094　一致　两表在截至 n 的整段相同且单射。第一表全域单射，第二表发生重值的两个不同编号都严格大于 n。

现行回译　无论已查到哪个编号，都可列两张表，在已查部分逐项相合且叶叶有别。第一张表在以后也一直如此，第二张却在未查部分给两片不同的叶子记下了相同的值。

**[Read.Leibniz.judge](systems/parallel/Leibniz.md#judge)**

~~~text
∃ (W : Bool → Bool → Prop) (a : Bool), W false a ∧ ¬ W true a ∧ (∀ i, ∃ x, W i x) ∧ ¬ ∃ x, ∀ i, W i x
~~~

所读回译　赦免合第一方的心愿却不合另一方。可让双方各有所愿，仍没有一项选择恰好人人都愿意。

T04-016　一致　赦免这一选项只合第一方心愿。两方各自都有所愿和不存在双方同愿的一项，由同一关系同时满足。

T09-022　一致　指定选项只合第一方心愿，另有逐方存在的愿望见证，同时明确排除了双方都愿意的同一选项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {I D : Type} (C : I → Prop) (T : D → I → Prop) (J B : D → Prop), (∀ d, J d → ∀ i, C i → T d i) → (∀ d, J d → B d) → ∀ a, (∃ i, C i ∧ i ≠ a) → ∀ d, J d → B d ∧ ∃ i, i ≠ a ∧ C i ∧ T d i
~~~

现行回译　若公正的裁断须顾及每一位利害相关者的处境，并由占优势的善来决定，且被告以外确有利害相关者，那么每个公正裁断都依据占优势的善作出，也都顾及了被告之外的相关者。

**[Read.Leibniz.meeting](systems/parallel/Leibniz.md#meeting)**

~~~text
3*2 = (2*3 : Nat) ∧ 3*2^2 = (12 : Nat) ∧ 2*3^2 = (18 : Nat) ∧ ¬ ∃ f : Nat → Nat, ∀ m v : Nat, f (m*v) = m*v^2
~~~

所读回译　质量乘速率相等，质量乘速率平方分别为十二与十八。不存在把前一个数单独作为输入就始终还原后一个数的函数。

T04-011　一致　三乘二与二乘三同为六，改用质量乘速率平方却分别得十二、十八，同一输入不能由函数给出两个结果。

T09-044　一致　两组质量与速率的积同为6，改乘速率平方后分别得12、18。同一输入需要两个输出，排除了所说的函数。

现行回译　两物体质量乘速率的值同为六，质量乘速率平方的值却分别为十二和十八。没有一种算法可以只凭前一个值总是算出后一个值。

**[Read.Leibniz.naturalOrder](systems/parallel/Leibniz.md#naturalorder)**

~~~text
∃ (fits : Bool → Prop) (mark : Bool → Bool → Bool), fits true ∧ mark true false ≠ mark true true ∧ (∀ w x y, fits w → mark w x = mark w y → x = y) ∧ (∃ w x y, ¬ fits w ∧ x ≠ y ∧ mark w x = mark w y) ∧ ¬ (∀ w x y, mark w x = mark w y → x = y)
~~~

所读回译　能给出一项准入条件和一种标志，在符合条件的一例中两项有别，且凡符合的场合同标志必同项。另有不合条件的一例，两项虽异却同标志，因而不能无条件推广。

T01-086　一致　合格场合标志能区分两项，且同标志必同项。不合格时的同标异项例子同时推翻无条件版本。

T07-083　一致　准入场合有实际区分两项的实例，且所有准入场合同标志都推出同项。未准入场合的同标异项足以否定无条件推广。

现行回译　可给出两个场合。第一个符合所设条件，两个对象的标志有别。凡符合条件，标志相同的就是同一个对象。另一个场合不合条件，两个对象却有相同的标志，所以不能删掉条件。

**[Read.Leibniz.organism](systems/parallel/Leibniz.md#organism)**

~~~text
∀ {X : Type} (P : X → X → Prop) (L : X → Prop), (∀ u, L u → ∃ v, P v u ∧ L v) → ∀ x, L x → ∀ n : Nat, ∃ z, L z ∧ Descent P L x n z
~~~

所读回译　若每个有机体都有一个也是有机体的组成者，从一个给定的有机体可沿这关系走任意给定的有限步，终点仍是有机体。

T04-029　一致　每步都从当前有机体走向同为有机体的组成者，步数先给定，再找符合这段有限下降关系的终点。

T11-065　一致　每一步都从有机体转向仍为有机体的组成者。任意给定有限步数后有相应终点，无须预给同一无限序列。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (P : X → X → Prop) (L : X → Prop), (∀ t, ¬ P t t) → (∀ a b c, P a b → P b c → P a c) → (∀ u, L u → ∃ v, P v u ∧ L v) → ∀ x, L x → ∀ n : Nat, ∃ y, L y ∧ Descent P L x (n+1) y ∧ P y x ∧ y ≠ x
~~~

现行回译　若部分关系有传递性，没有任何东西是自身的真部分，且每个有机体中都另有有机体为其真部分，那么从任一有机体向内取任意正数步，都可到达仍是有机体、属于起点而又有别于它的部分。

**[Read.Leibniz.pairwise](systems/parallel/Leibniz.md#pairwise)**

~~~text
∃ R : Fin 3 → Fin 3 → Prop, (∀ i j, ∃ a, R i a ∧ R j a) ∧ ¬ (∃ a, ∀ i, R i a)
~~~

所读回译　在三个对象上可有三条性质，每两条都有共同实例，却没有一物满足全部三条。

T04-018　一致　两处三元域分别给出性质和对象。共同实例可随所取的两条性质而变，不能为全部三条取同一实例。

T11-048　一致　两个索引域各有三项，共同实例可随性质对变化，最后一项明确排除三条性质共用一个实例。

现行回译　在三个对象上可以规定三条性质，每两条都有共同实例，没有一个对象满足全部三条。

**[Read.Leibniz.perfections](systems/parallel/Leibniz.md#perfections)**

~~~text
∀ N S P R : Prop, (N → S ∨ P) → ¬ S → (P → R) → ¬ R → ¬ N
~~~

所读回译　不相容若必然，便自明或可证。若不自明、证明须分析且不能分析，便排除了这种必然性。

T06-011　一致　必然性推出自明或可证，否定自明并由不能分析排除可证，就得到对必然性的否定。

T08-059　一致　若必然却不自明，就须可证，继而可分析。前提否定可分析，故排除必然。

现行回译　若不相容是必然真理，它就得自明或可证。它并不自明，证明须分析，所取的性质却不可分析。由此可知，不相容并非必然真理。

**[Read.Leibniz.places](systems/parallel/Leibniz.md#places)**

~~~text
∀ {X : Type} (u v : X → Int) (a : X), (∀ x y, u x - u y = v x - v y) ↔ ∀ x, u x = v x + (u a - v a)
~~~

所读回译　在有一个指定物的整数直线上，所有有向位置差保持，恰好当每一物都平移了与指定物相同的量。

T01-098　一致　取指定物作第二项，差值等式即给出所有物的共同位移，反过来作任意两物之差时该位移抵消。

T07-009　一致　令第二个物为指定物 a，就得各物的 u 与 v 之差都等于 a 处的差，反向相减也保持有向差。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X : Type} (u v : X → Int) (a b : X) (R : X → Prop), (∃ r, R r) → (∀ r, R r → v r = u r) → ((∀ r, R r → v b - v r = u a - u r) ↔ v b = u a)
~~~

现行回译　直线上有参照物，各参照物都留在原处。B 后来与它们的有向位置差逐一等于 A 先前与它们的有向位置差，当且仅当 B 后来的坐标等于 A 先前的坐标。

**[Read.Leibniz.rationalAnimal](systems/parallel/Leibniz.md#rationalanimal)**

~~~text
(2 : Nat) ∣ 6 ∧ (3 : Nat) ∣ 6 ∧ ¬ (2 : Nat) ∣ 3 ∧ ¬ (3 : Nat) ∣ 2 ∧ ¬ (∀ x y z : Nat, 0 < z → x ∣ z → y ∣ z → x ∣ y ∨ y ∣ x)
~~~

所读回译　二与三都整除六，却互不整除。即使有共同的正倍数，也推不出两数中的一个整除另一个。

T04-003　一致　二和三都整除正数六，两个方向的整除均不成立，恰好反驳了有正公倍数便可比较整除关系的全称式。

T09-017　一致　六是正的共同倍数，而二不整除三、三也不整除二，这一组数恰好否定末尾的普遍推论。

现行回译　二和三都整除六，却互不整除。因此，两个数同有一个正倍数，不能据此推出一个数整除另一个数。

**[Read.Leibniz.reply](systems/parallel/Leibniz.md#reply)**

~~~text
∃ D O R : Nat → Prop, (∀ i, O i → ¬ D i) ∧ (∀ i, R i ↔ ¬ O i) ∧ (∃ i, R i ∧ D i) ∧ (∃ j, R j ∧ ¬ D j) ∧ (∃ k, O k)
~~~

所读回译　一条反驳若成立，所信为假。反驳不成立时，所信在一例中真、另一例中假。另有反驳实际成立的例子。

T06-007　一致　R 逐项等同于反驳未成立。此范围内所信有真有假，另有反驳成立的例子且凡成立都排除所信。

T07-093　一致　R 由双条件恰表示反驳未成立，此时所信为真、为假各有一例。另有反驳成立的见证，且凡成立都使所信为假。

现行回译　可以给出三种情形。一条反驳成立时，所反驳的主张为假。这条反驳落空时，所反驳的主张可以在一例中为真，在另一例中为假。

**[Read.Leibniz.signs](systems/parallel/Leibniz.md#signs)**

~~~text
contains (130,35) (13,5) ∧ contains (130,35) (10,7) ∧ clash (130,35) ∧ ¬ (∀ x y z, contains x y → contains x z → ¬ clash x)
~~~

所读回译　一百三十与三十五这对数，逐位可由给出的两对数整除，自身两侧却同有因子五。逐位包含不能保证没有冲突。

T01-006　一致　两组除数分别逐位整除一百三十和三十五，五又同时整除这两数，正好反驳无冲突的通则。

T07-003　一致　十三和十都整除一百三十，五和七都整除三十五，而五又整除两侧，故这对数就是反例。

现行回译　一百三十能被十三和十整除，三十五能被五和七整除。两侧还同有因子五。所以即使主词数对分别包含两组谓词数，组成主词的规定仍可能冲突。

**[Read.Leibniz.squares](systems/parallel/Leibniz.md#squares)**

~~~text
(∀ i j : Nat, i*i = j*j → i = j) ∧ (∀ i : Nat, 0 < i → 0 < i*i) ∧ ¬ ∃ i : Nat, 0 < i ∧ i*i = 2
~~~

所读回译　平方相等的两个自然数相等。正数的平方是正的，却没有任何正整数的平方等于二。

T02-086　一致　自然数上平方相同则原数相同，正数平方仍正，末项另行排除正整数中存在二的平方根。

T10-066　一致　平方相等推出原数相等的范围是自然数，平方严格为正另需原数为正。最后排除的是平方为二的正整数。

现行回译　自然数若平方相等，原数就相等。正整数的平方仍是正整数，却没有正整数的平方等于二。

**[Read.Leibniz.tendency](systems/parallel/Leibniz.md#tendency)**

~~~text
∃ (F : Bool × Bool → Bool × Bool) (x y : Bool × Bool), x.1 = y.1 ∧ (F x).1 ≠ (F y).1 ∧ F (F x) = x ∧ F (F y) = y ∧ ¬ ∃ g : Bool → Bool, ∀ s, g s.1 = (F s).1
~~~

所读回译　两状态的显相相同，按同一规律推进一次后显相相反，再推进一次各自复原。只凭显相不能总预测下一显相。

T01-044　一致　同一变换使相同的首坐标变成不同值，两次后恢复两个完整状态，首次变化已排除仅据首坐标预测。

T07-074　一致　初态第一坐标相同，一步后该坐标相异，两步后两个完整状态各自复原。一步差异已经排除了只用显相的预测函数。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T C U R : Type} (P : T → Prop) (D : T → C → Prop) (E : C → U → Prop) (I : R → C → Prop) (W : R → U → Prop), (∀ t, P t → ∃ c, D t c) → (∀ t c, P t → D t c → ∃ u, E c u) → (∀ c u, E c u → ∃ r, I r c ∧ W r u) → ∀ t, P t → ∃ c u r, D t c ∧ E c u ∧ I r c ∧ W r u
~~~

现行回译　若当下每项思想都趋向某一变化，这样的变化都表达宇宙中的某一变化，而彼此相应的变化有共同的理由，就可以从当下任一思想找出它所趋向的变化、相应的宇宙变化以及同时说明两者的理由。

**[Read.Leibniz.transport](systems/parallel/Leibniz.md#transport)**

~~~text
∀ m d : Nat, m > 0 → d > 0 → action m d 2 = 2 * action m d 1 ∧ action m d 1 < action m d 2
~~~

所读回译　负荷和距离为正，以慢速为一、快速为二，按负荷乘距离再乘速率，快者恰为慢者两倍且严格较大。

T05-044　一致　正的负荷与距离使单位速率所得为正，速率翻倍时作用量既恰好翻倍又严格增加。

T10-052　一致　两次计算都用同一正负荷与正距离，速率由一改为二使乘积翻倍，正数条件也保证严格增大。

现行回译　对任意正的质量和路程，以慢者速率为一、快者速率为二，快者作用量等于慢者的两倍，因而严格较大。

**[Read.Leibniz.waves](systems/parallel/Leibniz.md#waves)**

~~~text
∀ a b : Nat, 0 < a + b → (0 < a ∨ 0 < b) ∧ (a + b ≠ b → 0 < a) ∧ (a + b ≠ a → 0 < b) ∧ (∃ x y : Nat, 0 < x + y ∧ x = 0)
~~~

所读回译　两个非负整数之和为正，至少一个为正。若逐项撤掉时总和各有变化，就各自为正。仍有总和为正、其中一项为零的例子。

T01-003　一致　分别撤掉甲或乙，剩下的是另一项。总和改变就表明所撤项为正，另容许第一项为零而和为正。

T12-018　一致　撤掉 a 后总和变为 b，撤掉 b 后变为 a，哪次改变了总和就说明那一项为正。只看总和为正，仍可有一项为零。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (H : Prop) (A P : W → Prop), H → ((∀ w, ¬ P w) → ¬ H) → (∀ w, H → A w) → (∀ w, A w → P w) → ¬ (∀ w, ¬ P w) ∧ ∀ w, A w ∧ P w
~~~

现行回译　既听到轰鸣，且一浪都无所知觉便听不到轰鸣，就不能说一浪都无所知觉。又若听到轰鸣须逐浪受到影响，每一浪带来的这种影响又伴有相应的知觉，就能逐浪说两项都具备。

**[Read.Leibniz.wheel](systems/parallel/Leibniz.md#wheel)**

~~~text
∀ {M : Type} (R : M → M → Prop), (∀ x, ∃ y, R y x) → ¬ ∃ x, ∀ y, ¬ R y x
~~~

所读回译　若任取候选运动均能指出一个更快的运动，就不存在没有其他运动更快的候选。

T02-041　一致　更快的运动在关系第一位。每个候选都有更快者，恰排除存在一个没有更快者的候选。

T08-057　一致　较快者放在关系的第一位。每个候选都有较快者，正好排除存在一个没有较快者的候选。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (A : Nat → Prop) (v : Nat → Nat), (∀ r, A r → ∃ s, A s ∧ r < s) → (∀ r s, A r → A s → r < s → v r < v s) → ¬ ∃ r, A r ∧ ∀ s, A s → v s ≤ v r
~~~

现行回译　若每一可取的半径都能再延长，且在这些半径上越远的端点转得越快，就没有一个可取的半径让端点的速度达到最大。

**[Read.Leibniz.wholeNumber](systems/parallel/Leibniz.md#wholenumber)**

~~~text
∀ (M : (Nat → Prop) → Nat → Prop) (G : Nat → Prop), (∀ x, G x → 0 < x) → ¬ G 1 → (∀ n, M (fun x => 0 < x) n → M G n) → (∀ F n, (∀ x, F x → 0 < x) → (∃ x, 0 < x ∧ ¬ F x) → M (fun x => 0 < x) n → ¬ M F n) → ¬ ∃ n, M (fun x => 0 < x) n
~~~

所读回译　G 只含正数又缺一。设全体正数每有一个数量，G 也有同一个数量，又设任一真部不得同数。这两条合用，排除了全体正数取得数量。

T04-065　一致　G只含正数又缺少一，因而是正数的真子集。正数全体若有数量，后两个前提便会分别肯定、否定G有该数量。

T11-032　一致　G 缺少正数一，故是真部。若全体有数量，G 既须同数又不得同数，从而排除这种数量。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {N : Type} (M : (Nat → Prop) → N → Prop), (∀ (f : Nat → Nat) (n : N), (∀ i j, f i = f j → i = j) → M (fun x => 0 < x) n → M (fun y => ∃ i, 0 < i ∧ y = f i) n) → (∀ F n, (∀ x, F x → 0 < x) → (∃ x, 0 < x ∧ ¬ F x) → M (fun x => 0 < x) n → ¬ M F n) → ¬ ∃ n, M (fun x => 0 < x) n
~~~

现行回译　若用单射配得的像与全体正整数同数，而全体正整数的任何真部分都不能与全体同数，就没有一个数能在这两个条件下充当全体正整数的数目。

**[Read.MacFarlane.familyBet](systems/parallel/MacFarlane.md#familybet)**

~~~text
∀ x n : Nat, 0 < n → x ≤ n → 100*x ≤ 99*n → x < 100*(n-x) ∧ (x > 100*(n-x) ↔ 100*n < 101*x)
~~~

所读回译　等权 n 份中 x 份赢一元，其余输一百。若赢面不超过百分之九十九，期望钱数为负。正收益须严格越过一百零一分之一百。

T01-022　一致　赢款为 x，亏款为一百倍的剩余份数。九成九以内前者更小，正收益的临界比较为 101x 大于 100n。

T12-073　有差异　公式中赢面不超过百分之九十九的限制也管到末尾的等价式。中文把正收益门槛另作一般陈述，且「须」只表示必要性。

现行回译　n 份等权机会中有 x 份赢一元，其余各输一百元，n 为正，0 ≤ x ≤ n。若赢面至多百分之九十九，那么总赢额小于总输额。在这个范围内，总赢额严格大于总输额与 101x \> 100n 等价。

**[Read.MacFarlane.turning](systems/parallel/MacFarlane.md#turning)**

~~~text
∀ {X : Type} (F L C : X → Prop), (∀ x, (F x ∧ L x) ↔ (F x ∧ C x)) ↔ ∀ x, F x → (L x ↔ C x)
~~~

所读回译　辨认与突转在事件中外延相同，当且仅当在每次福祸变化上，从无知到知而进入友敌关系和出自情节本身的构造恰好同时满足或同时落空。

T01-058　一致　两种事件都以福祸变化为共同条件，缺此条件时两边同假，有此条件才须比较其余两项是否同判。

T12-069　一致　两边都先限于福祸有变的事件。没有变化时两个合取同假，有变化时外延一致便等于其余两个条件逐次等值。

现行回译　若把两类事件的外延都取成一样，就要求在每次福祸变化上，从无知到知而导向友爱或敌对，和出自情节本身的构造，两项总是同时具备或同时缺少。反过来也成立。

**[Read.Marx.claims](systems/parallel/Marx.md#claims)**

~~~text
∀ g d : Nat, d < g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

所读回译　从同一正额中作相同且少于总额的扣除。剩余为 n，按二口和三口平均分的交叉乘积严格不等，也就没有一个相同的自然数份额可同时分尽两家所得。

T06-020　一致　同额扣除且扣额小于总额保证余额 n 为正，故三倍大于二倍，无法用同一自然数份额分别分尽。

T08-060　一致　扣除后 n 仍为正，三倍 n 严格大于二倍 n，因而同一自然数 r 无法同时满足两种分尽等式。

现行回译　两名劳动者交付同量劳动，各作同样的扣除，扣除额小于原额。所余同为正数 n，按二口和三口均分，交叉相乘有 3n 大于 2n，也找不到一个相同的整数份额能让两户都恰好分尽。

**[Read.Marx.combine](systems/parallel/Marx.md#combine)**

~~~text
∀ x y : Nat, 0 < x → 0 < y → ∃ z, x < z ∧ y < z ∧ z = x + y
~~~

所读回译　有两个正的原额，合成一额可各比原来大且与旧合计完全一样。

T05-040　有差异　公式对任意两个正原额都保证合成结果。中文“有两个正的原额”只明说存在这样一对。

T07-045　一致　给定两个正额，合成额取二者之和即可严格超过每一个原额，并保持原合计不变。

现行回译　任取两个正的自然数原额，均可合成一额，既比任一原额大，又恰等于原来两额之和。

**[Read.Marx.commune](systems/parallel/Marx.md#commune)**

~~~text
∀ {X : Type} (W T : X → Prop), (∀ x, W x → T x) → ∀ a, ¬ W a → (∃ p q : X → Prop, (∀ x, W x → ((p x ↔ T x) ∧ (q x ↔ T x))) ∧ p a ∧ ¬ q a) ∧ (∀ S P C : Prop, (S → P ∧ C) → (¬ P ∨ ¬ C) → ¬ S)
~~~

所读回译　只给一个地区内的过渡判断，可以有两种延伸，在该区完全相同，在区外指定的一例却相反。另若作为支点需要免于破坏并有正常发展条件，少一项就不足以担当这个角色。

T03-081　一致　区内过渡判断成立，两种延伸在区内与它相合，在指定区外项上一真一假。支点须两条件俱全，缺一便可排除。

T11-075　一致　两种延伸在区内都须与原判定相合，在指定区外点一真一假。支点的两项必要条件缺一即可排除它。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F T : Type} (P : F → Prop) (W : F → F → Prop), (∀ x y, W x y → P x) → ∀ a, ¬ P a → ∀ (B : T → T → Prop) (D N : T → Prop) (A : Prop), (A → ∃ i j, D i ∧ B i j ∧ N j) → (∀ y, ¬ W a y) ∧ (A → ∃ j, N j ∧ ∃ i, B i j ∧ D i)
~~~

现行回译　设所述西欧转变由私有制出发，农民共有的土地起初不属私有。又设村社要能起支点作用，须先消除破坏性影响，再保障自发发展的正常条件。于是，从这种共有出发，无论终点如何，都不属这里所述的那一步转变。村社若能起此作用，就须有一个保障条件的阶段，先前已有消除破坏性影响的阶段。

**[Read.Marx.costs](systems/parallel/Marx.md#costs)**

~~~text
∀ o n m p : Nat, p = m → (n + p = o + m ↔ n = o) ∧ (n + p < o + m ↔ n < o)
~~~

所读回译　给定总利润同总剩余价值相等，按两种成本口径算得的两种总额相等，恰好要求成本合计不变。后者成本较低也恰好使相应总额较低。

T06-087　一致　利润与剩余价值相等，比较两种总额时可消去同额加项，故总额相等与较低分别对应成本相等与较低。

T09-083　一致　利润与剩余价值相等时，可在两种总额中消去相等的加项。总额相等和严格较小分别与成本的同向比较等价。

现行回译　假定总利润等于总剩余价值，则生产价格合计等于价值合计，恰好要求按两种办法算出的成本合计相同。生产价格合计低于价值合计，也恰好要求用来算生产价格的成本合计更低。

**[Read.Marx.currency](systems/parallel/Marx.md#currency)**

~~~text
∀ m : Nat, (4*2 ≤ m ↔ 8 ≤ m) ∧ (4*2 ≤ 4*m ↔ 2 ≤ m) ∧ (2 ≤ m ∧ m < 8 → 4*2 ≤ 4*m ∧ ¬4*2 ≤ m)
~~~

所读回译　现金同时够用须至少八镑。若能全额周转四次，总支付能力达到八镑只须备足二镑。二至不足八镑时只有后一不等式成立。

T06-090　一致　同时支付四笔二镑要达到八镑，全额周转四次则二镑即可。含二而不含八的区间恰只通过周转条件。

T08-070　一致　同时支付与四次周转的门槛分别是八和二，故从二到不足八的范围只满足四倍现金足额这一式。

现行回译　同时付款须有八镑。让同一笔现金周转四次，备足两镑就能支付八镑。现金已有两镑却不到八镑时，只够后一种用法。

**[Read.Marx.eight](systems/parallel/Marx.md#eight)**

~~~text
2 + 6 = 8 ∧ 6 + 2 = 8 ∧ ¬∀ a b c d : Nat, a+b = 8 → c+d = 8 → a = c
~~~

所读回译　二加六与六加二都得八。两组的和都是八，不能保证各组的第一项相等。

T01-081　一致　二与六互换后同得八，第一加数却不同，正是一对推翻同和必同首项的例子。

T09-067　一致　两式交换加数仍都得八，第一项分别为二和六，正好给出两个和同为八而首项不同的见证。

现行回译　二加六与六加二都得八。两组分配的总数同为八，分给工资的第一项却可以不同。

**[Read.Marx.exchange](systems/parallel/Marx.md#exchange)**

~~~text
∀ c v m d w n : Nat, (bothMarkets c v m d w n ↔ v + m = d) ∧ (c+v+m)+(d+w+n) = (c+d)+((v+m)+(w+n)) ∧ bothMarkets 4000 1000 1000 2000 500 500 ∧ ¬ bothMarkets 4000 1000 1000 1900 600 500
~~~

所读回译　两类产品分项的供求都相等，恰好要求第一部类新增价值等于第二部类需补偿的不变部分。两边总数相等却无须这条件。原例分项都合，改动第二部类内部一百单位的构成，总数仍合，分项已不合。

T04-084　一致　分项同时平衡等价于第一部类新增价值等于第二部类不变资本。后者减一百并将另一项加一百，保持总额却破坏分项平衡。

T07-080　一致　两项市场等式都归结为 v 加 m 等于 d，总数等式则恒成立。把第二部类的一百从 d 移到 w 后仅分项失衡。

现行回译　两类产品各自供求相等，恰好要求第一部类的可变资本与剩余价值之和等于第二部类要补偿的不变资本。把两类合并，只比总数，等式总能成立。原例两类分开算也都相等，另把第二部类不变资本减一百、可变资本增一百，分项就不再相等。

**[Read.Marx.family](systems/parallel/Marx.md#family)**

~~~text
∀ w : Nat, 0 < w → ∃ v, w < v ∧ v < 4*w
~~~

所读回译　对正的原工资，存在一种全家合计工资，高于原工资又低于其四倍。每人各给一天，四天合计的每工作日平均数便低于原来。

T02-067　一致　合计工资 v 严格介于原工资与其四倍之间。将上界不等式两边同除以四，正得每工作日平均工资低于原工资。

T08-087　一致　合计 v 满足原工资小于 v 且 v 小于原工资四倍，后一个界正可改写为四个工作日的平均工资低于原工资。

现行回译　原工资取正数。存在一种全家的合计工资，比原来多，又不到原来的四倍。按每人各做一天算，平均每个工作日的工资就低于原来的日额。

**[Read.Marx.hourly](systems/parallel/Marx.md#hourly)**

~~~text
∀ r s t : Nat, (10*r = 5*36 ∧ 12*s = 5*36 ∧ 15*t = 5*36 ↔ r = 18 ∧ s = 15 ∧ t = 12) ∧ 12 < 15 ∧ 15 < 18
~~~

所读回译　用五分之一便士计时价。三个工作日各计三十六便士，时价依次只能是十八、十五、十二个单位，逐次下降。

T02-061　有差异　公式分别固定三个工作日为十、十二、十五小时。中文只给相同日薪，缺少据以唯一确定时价的工时。

T09-024　一致　按式中三个工作日各长10、12、15小时，36便士折为180单位，时价唯一为18、15、12，严格递减。

现行回译　以五分之一便士为时价单位，时价取自然数。十、十二、十五小时的三个工作日各得三十六便士，当且仅当三种时价依次为十八、十五、十二个单位。后三个数逐次严格下降。

**[Read.Marx.machine](systems/parallel/Marx.md#machine)**

~~~text
∀ p u k : Nat, (k < p + u ∧ ¬ k < p ↔ p ≤ k ∧ k < p + u) ∧ ((∃ b, b < p + u ∧ ¬ b < p) ↔ 0 < u) ∧ (0 < u → p < p + u ∧ ¬ p < p)
~~~

所读回译　用同一尺度记已付部分、未付部分和机器耗费。省总劳动而不省工资成本的范围，从已付部分起，到两部分之和以前。恰在未付部分为正时这个范围非空，机器费等于工资即为一例。

T01-100　一致　机器费下界含已付额，上界不含劳动总额。未付额为正时下界本身即可取，否则区间为空。

T10-029　一致　机器耗费不得低于已付额，又须严格低于总额。未付额为正恰使区间非空，取已付额就落在其中。

现行回译　用同一尺度记有酬劳动、无酬劳动和机器耗费。机器耗费至少等于有酬部分，又低于两部分之和时，用机器能省劳动，却省不了工资这笔开支。只要有无酬部分，就有这样的机价，等于工资的机价即为一例。反过来，有这样的机价就必有无酬部分。

**[Read.Marx.plots](systems/parallel/Marx.md#plots)**

~~~text
∀ {X V : Type} (v : X → V) (R : X → X → Prop), (∀ x y, R x y → v x = v y) → ∀ a b, v a ≠ v b → ¬ Chain R a b ∧ ∃ f : X → Nat, (∀ i j, f i = f j) ∧ ¬ Chain R a b
~~~

所读回译　每条联系都只在村内时，两个不同村的家庭之间没有任意有限长的这种联系链。所有家庭都可取同一利益标号，而这条链仍不存在。

T01-030　一致　沿有限链每一步都保持村号，跨村便没有这类链。另给全体相同利益号不影响原联系。

T09-015　一致　每步保留村别，有限链也保留村别。另给全体家庭同一自然数标号，仍不能连起异村两家。

现行回译　若每一条联系都只在同村各户之间，经过任意有限次传递也联系不到别村。即使另给所有家庭标上同一种利益，两个不同村的家庭仍无这样的联系链。

**[Read.Marx.remaining](systems/parallel/Marx.md#remaining)**

~~~text
∀ w : Nat, (30*w = 6*20 ↔ w = 4) ∧ (10*w = 2*20 ↔ w = 4) ∧ 10*16 = 8*20 ∧ 10*4 ≠ 8*20
~~~

所读回译　按全批单价代表六先令的恰为四磅，正占十分之二。十六磅才是十分之八，四磅不符。

T06-057　一致　全批三十先令对应二十磅，六先令和十分之二都唯一对应四磅，十分之八则对应十六磅并排除四磅。

T10-077　一致　以三十先令对应二十磅，六先令与总量的十分之二各自恰对应四磅。十分之八对应十六磅，四磅确实不符。

现行回译　照全批单价算，四磅恰好代表六先令，占全批十分之二。十六磅才是十分之八。

**[Read.Marx.senior](systems/parallel/Marx.md#senior)**

~~~text
∀ d : Nat, 23 ≤ d → (d-23 = 0 ↔ d = 23) ∧ 46-23 = 23 ∧ (52-23)*100 = 126*23 + 2 ∧ (42-23)*100 = 82*23 + 14 ∧ 52-23 < 2*(46-23) ∧ 0 < 42-23
~~~

所读回译　必要劳动固定二十三格。原日剩二十三格。延至五十二格，率为百分之一百二十六又二十三分之二，剩余劳动未加倍。缩为四十二格，率仍有百分之八十二又二十三分之十四。刚好二十三格才归零。

T02-050　一致　限于日长至少二十三格，归零恰在下限。两个百分率的余数分别为二与十四，延长后也未达原剩余的两倍。

T08-092　一致　日长至少二十三时，唯有等于二十三才无剩余。剩余二十九和十九乘百除以二十三，商余依次为 126 余 2、82 余 14。

现行回译　每格十五分钟，必要劳动固定二十三格。原工作日的剩余劳动为二十三格。延至五十二格，剩余劳动二十九格，剩余价值率为百分之一百二十六又二十三分之二。缩为四十二格，仍有十九格，率为百分之八十二又二十三分之十四。工作日只够二十三格时剩余劳动归零。

**[Read.Marx.seventh](systems/parallel/Marx.md#seventh)**

~~~text
∀ v w : Nat, 0 < v → 0 < w → (v < w ↔ 4*(v+v) < 7*w+w) ∧ 8*w = 7*w+w ∧ 5*w ≠ 7*w+w ∧ (∃ t : Nat, 0 < t ∧ v+v < 7*t+t ∧ ¬v < t)
~~~

所读回译　后期可变额增大恰须新总额超过旧总额四倍。后期总额为可变额八倍，不能作五倍。还可让总额增加而可变额不增。

T01-010　一致　两期总额各为本期可变额的二倍和八倍。新总额超过旧总额四倍恰对应可变额增加，两期可变额相等时总额也能增加。

T12-054　有差异　公式要求两期可变额都为正，中文遗漏这项限制。后期可变额为零时，五倍与八倍就相等。

现行回译　两期可变资本 v、w 都取正的自然数，旧总额 v+v，新总额 7w+w。w 大于 v 当且仅当新总额大于旧总额的四倍。新总额等于 8w，异于 5w。任给这样的 v，还能另取正整数 t，使 7t+t 超过旧总额而 t 不大于 v。

**[Read.Marx.shares](systems/parallel/Marx.md#shares)**

~~~text
∀ x y : Nat, x ≠ y → ∃ a b c d : Nat, a+b = 2*(x+y) ∧ c+d = a+b ∧ a = 2*x ∧ b = 2*y ∧ c = d ∧ a ≠ c
~~~

所读回译　两人时数不同，可取两份总额相同的分配表。第一张按工时各给两倍单位，第二张对分，第一人的所得会改变。

T01-026　一致　首份给两人各自时数的两倍，次份平分同一总额，各得两人时数之和，时数有别使第一人的份额改变。

T10-057　一致　第一份按各自工时的两倍分配，第二份总额相同且均分。两人工时不等保证第一人的两次所得有别。

现行回译　两人劳动时数不同，可列两份总额相同的分配表。一份给每个人相当于其工时两倍的单位，另一份让两人均分，两表中第一人的所得有差别。

**[Read.Marx.timber](systems/parallel/Marx.md#timber)**

~~~text
¬ ∃ f : Bool → Prop, ∀ x, f (detached x) ↔ takesProperty x
~~~

所读回译　按论辩中给定的分类，若只看木头在行为之前是否已经脱离树，就没有一条规则能逐案还原取走它是否侵害所有权的判断。

T04-070　一致　砍下的和自然掉落的木头都已脱离树，取走二者的判断却相反，因此只以脱离与否为输入无法逐案判准。

T09-039　一致　砍下与自行掉落的木头都已脱离树，侵害所有权的分类却相反，故仅以脱离与否为输入无法逐案还原。

现行回译　按马克思对三种行为所作的判断，只查拾取以前木头是否已离树，无法逐案辨出取走它是否侵害所有权。

**[Read.Marx.transport](systems/parallel/Marx.md#transport)**

~~~text
∀ {E : Type} (travel deal : E → Prop), (∃ x, deal x ∧ ¬travel x) → (∃ x, travel x ∧ ¬deal x) → ¬(∀ x, deal x → travel x) ∧ ¬(∀ x, travel x → deal x)
~~~

所读回译　给定成交而未移位、移位而未成交的两个事例，两种全称蕴涵分别失败。

T03-008　一致　成交而未移位否定成交必移位，移位而未成交否定移位必成交，两个反例各有对应。

T10-037　一致　成交却未移位直接反驳成交必移位，移位却未成交反驳移位必成交，两条全称断言分别被否定。

现行回译　若有成交却未移位的货物，也有移位却未成交的货物，就既不能从成交推定货物已经运送，也不能从运送推定已经成交。

**[Read.Marx.yarn](systems/parallel/Marx.md#yarn)**

~~~text
∀ n : Int, 15*n-(12*n+3) = 3*(n-1) ∧ (15*n > 12*n+3 ↔ 1 < n) ∧ 15*1 = 12*1+3 ∧ 15*2 = 12*2+3+3
~~~

所读回译　按批数乘十五，扣每批十二和整日一次的三，差为批数减一的三倍。超过一批才有正差。一批恰偿支出，两批多三。

T01-089　一致　固定的三只扣一次，差等于批数减一之后再乘三，超过一批才为正。一批正好抵偿，两批剩三。

T10-095　一致　收入扣除两类支出，差额为批数减一后再乘三。差额为正恰在批数大于一，一批和两批分别得到零和三。

现行回译　每批十五先令，扣去每批的十二和整日只付一次的三，余额等于批数减一再乘三。超过一批才有正余额。一批恰好补回预付，两批多出三先令。

**[Read.Russell.analogy](systems/parallel/Russell.md#analogy)**

~~~text
∀ {D : Type} (O B : D → Prop), (∀ A : D → Prop, (∀ i, O i → (A i ↔ B i)) → ∀ i, B i → A i) ↔ ∀ i, B i → O i
~~~

所读回译　即使已查范围内原因候选与迹象同现同缺，要对任意这种候选都能从迹象必然推回，必须且只须凡有迹象都已查过。

T03-070　一致　若迹象全落在已查范围，范围内同现同缺便足以反推。反之把候选限为已查且有迹象者，即得范围要求。

T11-085　一致　在已查范围与迹象同判的候选全都可由迹象推出，恰要求所有显迹象的个案都在已查范围内。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (feeling act mine canObserve : E → Prop) (causes : E → E → Prop) (b : E), act b → (∀ (y : E), act y → ∃ (x : E), causes x y) → (∀ (x y : E), causes x y → act y → feeling x) → (∀ (x : E), feeling x → ¬mine x) → (∀ (x : E), feeling x → canObserve x → mine x) → ∃ (x : E), feeling x ∧ causes x b ∧ ¬mine x ∧ ¬canObserve x
~~~

现行回译　若这类举动都有前因，且只有某类思想或感受才能作它们的前因，眼前这项举动的前因就属这一类。此时我自己没有这类感受或思想。若我只能直接观察自己的内心活动，这个前因就超出我的直接观察。

**[Read.Russell.broadcast](systems/parallel/Russell.md#broadcast)**

~~~text
∃ s : Bool → Bool, ∃ form : Bool → Nat, (∀ i j, form (s i) = form (s j)) ∧ ¬ ∃ o, ∀ i, s i = o
~~~

所读回译　两个听者的直接来源可在所取的结构记号上完全一样，却是两个来源。

T05-018　一致　两听者所得的结构记号相同，无单一来源能涵盖二者，因而两个来源确实相异。

T09-076　一致　两位听者所接来源经结构函数所得的值相同，却找不到两人所接的同一来源。两人域中这正说明来源有别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A W I : Type} {S : I → Type} (source : A → A → Prop) (wave : W → W → Prop) (heard : (i : I) → S i → S i → Prop), samePattern source wave → (∀ (i : I), samePattern wave (heard i)) → (∀ (i : I), samePattern source (heard i)) ∧ ∀ (i j : I), samePattern (heard i) (heard j)
~~~

现行回译　取公设所说的共同来源。若从中心事件到电磁波、从波到各听者的感觉都能把所考察的时空关系一一配上，中心事件就与各人的感觉有这种对应，任意两个听者的感觉也有。

**[Read.Russell.coextension](systems/parallel/Russell.md#coextension)**

~~~text
∀ {F A : Type} (v : F → A → Prop) (L C : F → Prop) (p q : F), (∀ a, v p a ↔ v q a) → (derived v L C p ↔ derived v L C q)
~~~

所读回译　两个表达式在所有对象上相合，寻找满足条件的低阶同外延代表就给出同一答案，原条件本身可以检查写法。

T03-062　一致　低阶代表须与原式逐点同值并满足 C。两原式同值便可共用代表，C 本身无须对同值表达式一视同仁。

T11-084　一致　同外延使合格低阶代表对两式可通用。检查条件 C 直接作用于写法，并未被要求逐外延同判。

现行回译　两个输入对同一批对象成立，凡能代表其中一个并满足原条件的谓词性函数，也都能代表另一个。于是衍生函数对二者同真同假。

**[Read.Russell.competition](systems/parallel/Russell.md#competition)**

~~~text
∀ {X : Type} (A L E : X → Prop), (∀ x, L x) → (freeOn A L E ↔ (∀ x, A x) ∧ (∀ x, E x))
~~~

所读回译　若各意见所受法律待遇均合要求，在三项并取的判准下，还要每一方都能陈述理由并免于经济上的区别待遇。

T06-042　一致　三项并取且法律条件已普遍满足，各方能陈述理由且免受经济区别待遇这两项合起来就既必要又充分。

T09-001　一致　三项须对每一方同时成立。法律待遇一项已满足，余下两项对各方都成立就恰好达标。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {B J : Type} (access civil financial : B → Prop) (consider : J → B → Prop), (∀ (b : B), financial b → ∀ (c : B) (j : J), consider j c → consider j b) → (freeOn access civil financial → ∀ (b c : B), (∃ (j : J), consider j b) ↔ ∃ (j : J), consider j c) ∧ (∀ (b c : B), (∀ (j : J), ¬consider j b) → (∃ (j : J), consider j c) → ¬freeOn access civil financial) ∧ ∀ (fit : J → Prop), (∀ (j : J) (b : B), consider j b ↔ fit j) → ∀ (b c : B) (j : J), consider j b ↔ consider j c
~~~

现行回译　固定求职者的工作能力。若有自由竞争，换一种信念不能使原有的求职机会全数消失。若持一种信念有岗位可求，持另一种却处处被拒，这项要求便落空。若各处只按胜任与否考虑人选，换信念就不会改变任何一处的机会。

**[Read.Russell.directed](systems/parallel/Russell.md#directed)**

~~~text
∀ {A : Type} (R : A → A → Prop) (x y : A), R x y → ¬ R y x → ¬ ∃ V : (A → Prop) → Prop, ∀ i j, V (fun z => z = i ∨ z = j) ↔ R i j
~~~

所读回译　只要有一对人正向关系成立、倒过来不成立，便不能只凭这两人的无序集合在所有场合判关系是否成立。

T03-052　一致　交换两人不改变无序集合，却能把给定关系从成立变为不成立，同一集合判据无法覆盖这两个次序。

T08-006　一致　交换两人不会改变集合的成员条件，故同一集合上的判定无法给正反两向不同的值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D R : Type} (unites : R → D → D → Prop) (othello desdemona cassio : D) (love : R), desdemona ≠ cassio → othello ≠ cassio → let j := Judgment.mk othello desdemona love cassio; let k := Judgment.mk othello cassio love desdemona; let l := Judgment.mk cassio desdemona love othello; j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ sameIngredients j k ∧ sameIngredients j l ∧ (corresponds unites j ↔ unites love desdemona cassio) ∧ (corresponds unites k ↔ unites love cassio desdemona) ∧ (corresponds unites l ↔ unites love desdemona othello)
~~~

现行回译　三次判断所涉的人和关系相同，换位后却是三个不同的判断。它们若真，爱就须依次把苔丝狄蒙娜与凯西奥、凯西奥与苔丝狄蒙娜、苔丝狄蒙娜与奥瑟罗联结起来，每次都是前者爱后者。

**[Read.Russell.drift](systems/parallel/Russell.md#drift)**

~~~text
∀ n : Nat, 1 < n → ∃ v : Nat → Nat, (∀ t, v t ≤ v (t+1) ∧ v (t+1) ≤ v t + 1) ∧ v 0 + 1 < v n
~~~

所读回译　不论给出哪一个大于一的时刻，都有每步非降且最多增一的序列，到那里已超出初值的一单位范围。

T06-004　一致　先任给大于一的时刻，再选序列。每步增量在零与一之间，指定时刻的值严格大于初值加一。

T10-072　一致　先给出大于一的 n，再取序列。每一步只可维持或增加一，到第 n 步的值则必须严格大于初值加一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E T S : Type} (time : E → T) (place : E → S) (nearTime : T → T → Prop) (nearPlace : S → S → Prop) (similar : E → E → Prop) (record : E → Prop) (a : E), record a → (∀ (t : T), nearTime (time a) t → ∃ (b : E), time b = t ∧ nearPlace (place a) (place b) ∧ similar a b) → (∀ (x y : E), continuation time place nearTime nearPlace similar x y → record x → record y) → let step := continuation time place nearTime nearPlace similar; (∀ (t : T), nearTime (time a) t → ∃ (b : E), time b = t ∧ step a b ∧ record b) ∧ ∀ (b : E), Chain step a b → record b
~~~

现行回译　取公设所说的常见情形。按常识的认法，在每个邻近时刻都能找到属于这段经历的相似事件。这些事件若按邻近和相似逐件接成一串，依次认下去，末一件也属于这段经历。

**[Read.Russell.empiricism](systems/parallel/Russell.md#empiricism)**

~~~text
∀ {P : Type} (T K E : P → Prop) (e : P), (T e → ∀ p, K p → E p) → ¬ E e → (K e → T e) → ¬ K e
~~~

所读回译　若原则真则所知皆具相应经验根据，原则本身欠缺它，又若知道这个原则就要求它真，那么不能知道它。

T03-056　一致　假设知道原则会使它为真，继而要求它自己也有经验根据，与已给的缺失冲突，故推出不知该原则。

T10-076　一致　若知道原则便要求它真，原则真又使所知皆有经验根据。将这条要求用于原则本身，就与它欠缺根据相冲突。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (actual know experiential : P → Prop) (e : P), (actual e → ∀ (p : P), know p → experiential p) → actual e → (know e → experiential e) ∧ (¬experiential e → ¬know e)
~~~

现行回译　在原则为真的条件下，若知道这条原则，它也得有原则所要求的经验根据。由此，若它自己没有这样的根据，就不能知道它。

**[Read.Russell.failedUse](systems/parallel/Russell.md#faileduse)**

~~~text
∀ {A : Type} (K W : A → Prop), (∀ x, ¬ K x) → ¬ theAuthor K W ∧ ¬ theAuthor K (fun a => ¬ W a)
~~~

所读回译　无王时，恰有一王且他明智不成立，恰有一王且他不明智也不成立。

T01-076　一致　两个摹状句都要求恰有一王，无王即同时排除了二者的存在条件，明智的否定仍在第二个摹状句内。

T12-036　一致　两个摹状句都先要求存在唯一的王，再分别给他明智与不明智的谓词。无王使两句一并落空。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (king wise refers : D → Prop), (∀ (x : D), refers x → king x) → (∀ (x : D), ¬king x) → (¬∃ (x : D), refers x) ∧ ¬ofReferent refers wise ∧ (¬ofReferent refers fun (x : D) => ¬wise x) ∧ ¬theOne king wise ∧ ¬theOne king fun (x : D) => ¬wise x
~~~

现行回译　当时无王，就没有成功指到的国王，谈不上指到他并肯定或否定他的明智。按罗素的分析，恰有一王且他明智不成立，恰有一王且他不明智也不成立。

**[Read.Russell.fed](systems/parallel/Russell.md#fed)**

~~~text
∀ k : Nat, ∃ P Q : Nat → Prop, (∀ i, i < k → P i ∧ Q i) ∧ (∀ i, P i) ∧ ¬ Q k
~~~

所读回译　任给一段有限时间，有两份历程在此期间天天都喂。一份一直喂，另一份到下一日不喂。

T05-021　一致　先任取期限 k，再给两历程，前 k 日均喂，首份始终喂，另一份在紧接着的那一天不喂。

T09-050　一致　对任意 k，两历程在所有小于 k 的日期都喂食。第一份延续到全部日期，第二份只规定第 k 日不喂。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {H T P : Type} [LT P] (paired : H → T → Prop) (seen : T → Prop) (next : T) (chicken : H), (∀ (h : H) (t : T), seen t → paired h t) → ¬paired chicken next → ∀ (chance : (H → Prop) → P) (add : P → P → P) (zero : P), (∀ (f g : H → Prop), (∀ (h : H), f h → ¬g h) → (chance fun (h : H) => f h ∨ g h) = add (chance f) (chance g)) → (∀ (x : P), add x zero = x) → (∀ (x y z : P), add x y < add x z ↔ y < z) → let fresh := fun (h : H) => paired h next; let general := fun (h : H) => ∀ (t : T), paired h t; let exception := fun (h : H) => paired h next ∧ ∃ (t : T), ¬paired h t; (¬∀ (h : H), (∀ (t : T), seen t → paired h t) → fresh h) ∧ (∀ (h : H), general h → fresh h) ∧ chance fresh = add (chance general) (chance exception) ∧ (chance general < chance fresh ↔ zero < chance exception) ∧ (chance exception = zero → chance general = chance fresh)
~~~

现行回译　此前各例都相伴，仍不能保证下一例。普遍律若真则下一例也真。下一例相伴的概率，等于普遍相伴的概率加上下一例相伴而别处有例外的概率。后一项为正恰是普遍律的概率严格较小的条件。若它是零，两种概率就相等。

**[Read.Russell.floorPay](systems/parallel/Russell.md#floorpay)**

~~~text
∀ n k : Nat, 0 < k → ∃ pay : Bool → Nat, (∀ b, n ≤ pay b) ∧ pay true = pay false + k ∧ pay false < pay true
~~~

所读回译　给定基数与正的增给额，可以安排两种领取额，二者都达下限，具增给资格的那份多给这笔金额。

T01-070　一致　两笔领取额均不低于给定基数，有资格者恰好多领给定正数，故其领取额也严格更高。

T07-087　一致　两种领取额都至少为 n，具资格者所得等于另一份加 k。由于 k 为正，差额恰为 k 且严格多于另一份。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D W P : Type} [LT P] (useful : W → Prop) (willing doing : D → W → Prop) (base : P) (income : D → P), (∀ (x : D), income x = base ∨ base < income x) → (∀ (x : D), base < income x ↔ qualified useful willing x) → ∀ (idle : D), qualified useful willing idle → (∀ (w : W), ¬doing idle w) → base < income idle ∧ (∀ (x : D), (∀ (w : W), useful w → ¬willing x w) → income x = base) ∧ (¬∀ (x : D), base < income x → ∃ (w : W), doing x w) ∧ ∀ (x : D), ¬qualified useful willing x → income x < income idle
~~~

现行回译　仍愿意做有用工作而眼下无工可做的人，照这个办法仍有增给。不愿做任何获认可工作的人只得维生的一份，低于前一人。若只向实际在工作的人发增给，便漏掉了前一种人。

**[Read.Russell.frown](systems/parallel/Russell.md#frown)**

~~~text
∃ S : Bool → Bool → Prop, (∀ a b c, S a b → S a c → b = c) ∧ S true false ∧ S false false ∧ (true : Bool) ≠ false
~~~

所读回译　有一种对应，每个左项至多有一个右项，但两个不同的左项都配到同一右项。

T04-075　一致　对同一左项给出的两个右项必须相等，但真、假这两个不同左项都配到假，说明右项可以重合。

T08-001　一致　右项唯一只约束同一左项，真、假这两个不同左项仍可同配到假。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E N F : Type} (near : E → N) (far : E → F) (plain frowning : E), near plain ≠ near frowning → far plain = far frowning → ∀ (project : N → F), (∀ (x : E), project (near x) = far x) → (∃ (n : N), ∃ (m : N), n ≠ m ∧ project n = project m) ∧ (¬∃ (restore : F → N), ∀ (x : E), restore (far x) = near x) ∧ ∀ (x y : E), far x ≠ far y → near x ≠ near y
~~~

现行回译　若每种近景给出一定的远景，皱眉与未皱眉这两种近景就对应同一远景。凭远景不能逐一认回近景。远景若已有差别，相应的近景必有差别。

**[Read.Russell.gaps](systems/parallel/Russell.md#gaps)**

~~~text
∀ R : Nat → Nat → Prop, (∀ s t, R s t → ∃ u, s < u ∧ u < t ∧ R s u) → ∀ s t, ¬ R s t
~~~

所读回译　若每段联系都须能取严格居中的时刻且首段还是联系，就连一段联系也留不下。右端时刻不能无限下降。

T05-098　一致　同一左端下每段联系都要再找严格居中的右端，自然数右端不能无限递减，故所有联系都被排除。

T10-027　一致　每次保留起点并取严格较小的终点，所得仍须满足原关系。自然数终点不能无限下降，故该关系处处不成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (cause touches : E → E → Prop) (between : E → E → E → Prop), (∀ (x z : E), cause x z → ¬touches x z → ∃ (y : E), between x y z ∧ cause x y ∧ cause y z) → ∀ (n : Nat) (x z : E), cause x z → refined cause touches between n x z
~~~

现行回译　按这一条件，任给有限的层数，都能对一条因果联系逐层细分。遇到邻接的一段就停，其余各段都能找到中介，前后两段再分别处理。

**[Read.Russell.generals](systems/parallel/Russell.md#generals)**

~~~text
∀ {A Q : Type} (V : Q → A → Prop), (∃ q, ∀ a, ¬ V q a) → (∀ a, ∃ q, ∀ x, V q x ↔ x = a) → (∀ p q, ∃ r, ∀ x, V r x ↔ V p x ∨ V q x) → ∀ xs : List A, ∃ f, ∀ a, V f a ↔ a ∈ xs
~~~

所读回译　能表示空项、每个单项且能作二项析取，便能对任何有限列出的名单造出一个恰好圈中名单上那些人的谓词。

T02-045　一致　空项和每个单项均可表示，又能合成二项析取，所得谓词逐人等价于在给定有限名单内。

T09-010　一致　空谓词处理空名单，单项谓词借二项析取逐个添入。末尾的双向条件保证恰好选中名单中的人。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D P : Type} (holds : P → D → Prop) (needed : P → Prop) (a : D) (rest : List D), (∀ (x : D), x ∈ a :: rest ↔ ∀ (p : P), needed p → holds p x) → (∀ (x : D), x ∈ a :: rest → ∃ (p : P), ∀ (y : D), holds p y ↔ y = x) → ∃ (test : Enumeration P), ∀ (y : D), satisfies holds test y ↔ ∀ (p : P), needed p → holds p y
~~~

现行回译　假定名单上至少有一人，恰好列尽兼有各项所需品性的人，每位列名者又有一个只有他才满足的谓词。可以写出一个有限析取式，对每个人都与「具有全部所需品性」等价。

**[Read.Russell.givenTwo](systems/parallel/Russell.md#giventwo)**

~~~text
∀ a b c d : Nat, (a+b)*(a+c) < a*(a+b+c+d) ↔ b*c < a*d
~~~

所读回译　按第一项与新证据同有、仅前者、仅后者、同无依次计数。得到证据后第一项的频率严格升高，交叉相乘恰等于异侧两格之积小于对角两格之积。

T01-038　一致　按四格次序交叉相乘，左积是两项边际数相乘，右积是同有数乘总数，约去共有项便得 bc 小于 ad。

T09-064　一致　原频率分子为 a＋b，证据内频率分子为 a。交叉乘后消去公共项，恰剩仅有一项的两格之积小于同有与同无之积。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {H P : Type} [LT P] [Mul P] (zero : P) (chance : (H → Prop) → P) (given : (H → Prop) → (H → Prop) → P), (∀ (f g : H → Prop), zero < chance g → given f g * chance g = chance (both f g)) → (∀ (x y z : P), zero < z → (x < y ↔ x * z < y * z)) → ∀ (a b rule : H → Prop), zero < chance (both b rule) → zero < chance (both a rule) → zero < chance (both a b) → (chance a < given a (both b rule) ∧ chance b < given b (both a rule) ∧ chance rule < given rule (both a b) ↔ chance a * chance (both b rule) < chance (allThree a b rule) ∧ chance b * chance (both a rule) < chance (allThree a b rule) ∧ chance rule * chance (both a b) < chance (allThree a b rule))
~~~

现行回译　以另外两项合取为证据，三份证据的概率都须为正。每一项在得到证据后概率都提高，当且仅当三项合取的概率分别大于每一项原有的概率与相应证据的概率之积。

**[Read.Russell.history](systems/parallel/Russell.md#history)**

~~~text
∀ {A B C : Type} (r : A → B → C) (_a : A), (∃ g : B → C, ∀ h s, r h s = g s) ↔ ∀ h k s, r h s = r k s
~~~

所读回译　给定一个可用的经历，反应函数可去掉经历项，恰在同一刺激下换经历从不改变反应时。

T06-052　一致　给定一个可用经历就能固定经历输入。只依刺激的函数存在，等价于任意更换经历都不改变同一刺激的反应。

T08-073　一致　同一刺激下反应若与经历无关，可固定给定的经历定义 g。反过来，共用 g 保证换经历不改反应。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {H S Y B : Type} (response : H → S → Y) (first second : H) (smoke : S), response first smoke ≠ response second smoke → (¬∃ (f : S → Y), ∀ (h : H), response h smoke = f smoke) ∧ ∀ (trace : H → B) (react : B → S → Y), (∀ (h : H) (s : S), response h s = react (trace h) s) → trace first ≠ trace second
~~~

现行回译　闻到同一股烟味，两个人的回忆若有不同，就不能单凭烟味确定他们的回忆。若把过往经历留在脑中的痕迹和当前刺激合起来定出反应，两人脑中的痕迹必有不同。

**[Read.Russell.interference](systems/parallel/Russell.md#interference)**

~~~text
∀ {D : Type} (T O L : D → Prop), (∀ x, ¬ T x → L x → O x) → ∀ x, ¬ T x → ¬ O x → ¬ L x
~~~

所读回译　若无技术需要时每次可正当限制自由都须有重要公共秩序理由，那么两项理由俱缺时没有这种许可。

T03-020　一致　在没有技术需要的前提下，许可限制蕴涵有秩序理由。再给定秩序理由缺失，就能否定许可。

T11-004　一致　在无技术需要时，许可限制蕴涵有秩序理由。再排除该理由就能排除许可。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (technical order limit propaganda incite : D → Prop), (∀ (x : D), ¬technical x → limit x → order x) → (∀ (x : D), propaganda x → ¬incite x → ¬limit x) → (∀ (x : D), ¬technical x → ¬order x → ¬limit x) ∧ ∀ (x : D), propaganda x → ¬technical x → limit x → order x ∧ incite x
~~~

现行回译　技术需要和重大秩序理由俱缺时，干预便无根据。对一项技术上不必集体决定的宣传活动，若要正当干预，得既有重大秩序理由，又确有煽动违法的情形。

**[Read.Russell.inventory](systems/parallel/Russell.md#inventory)**

~~~text
∀ {X : Type} (L : X → Prop), (∀ P : X → Prop, (∀ i, L i → P i) → ∀ i, P i) ↔ ∀ i, L i
~~~

所读回译　可以把每个在清单中逐项成立的条件都推广到全域，恰当清单没有遗漏。

T02-003　一致　左侧把清单上成立的任意谓词推广到全域，取清单谓词自身便得右侧的无遗漏条件。

T09-059　一致　推广规则遍及所有谓词，故可用入选清单这一条件本身推出全域入选。若本无遗漏，逐项成立就已覆盖全域。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D I : Type} (fact : D → Prop) (entry : I → D), (∀ (i : I), fact (entry i)) → ((∀ (x : D), fact x ↔ ∃ (i : I), entry i = x) ↔ ∀ (p : D → Prop), (∀ (i : I), p (entry i)) → ∀ (x : D), fact x → p x)
~~~

现行回译　设每条记述都属实。清单恰好列尽个别事实，当且仅当凡在每一条所记的事实中都成立的性质，也在全部个别事实中成立。

**[Read.Russell.joint](systems/parallel/Russell.md#joint)**

~~~text
∀ a b c : Nat, a ≤ a + b ∧ a + b ≤ a + b + c
~~~

所读回译　三项都成立的次数不多于第一项成立的次数，后者不多于总数。b 包括第一项成立却未三项齐全的所有情况。

T05-047　一致　三项齐全计作 a，首项成立而未齐全计作 b，首项未成立计作 c，依次累加即得两重不等式。

T09-023　一致　把三项齐全计为 a，第一项成立的其余情形计为 b，再加第一项不成立的 c，两道不等式依次给出所述界限。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {H P : Type} [LE P] [Add P] (chance : (H → Prop) → P), (∀ (f g : H → Prop), (∀ (h : H), f h → ¬g h) → (chance fun (h : H) => f h ∨ g h) = chance f + chance g) → (∀ (f g : H → Prop), chance f ≤ chance f + chance g) → ∀ (a b rule : H → Prop), chance (allThree a b rule) ≤ chance a ∧ chance (allThree a b rule) ≤ chance b ∧ chance (allThree a b rule) ≤ chance rule
~~~

现行回译　三者合取的概率既不超过第一项事实的概率，也不超过第二项的概率，还不超过那条原则的概率。每一项都能分成三者齐备和该项成立却未齐备两部分，后者的概率非负。

**[Read.Russell.microscope](systems/parallel/Russell.md#microscope)**

~~~text
∀ {D E F : Type} (p : D → E) (q : D → F), (∀ a b, q a = q b → p a = p b) ↔ ∀ C : E → Prop, ∃ K : F → Prop, ∀ a, C (p a) ↔ K (q a)
~~~

所读回译　精细记录相同总能保证粗看相同，恰好每个对粗看分类的条件都能在精细记录中找出等效条件。

T06-058　一致　粗看由精细记录决定，恰在每个粗分类都能用精细记录上的某个条件逐项重现时成立。条件可随分类而变。

T11-045　一致　细记录 q 同值须保证粗记录 p 同值。右侧允许每个粗分类另选一个细分类，对所有个案同判。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {O S V L : Type} (stim : O → S) (eye : O → V) (lens : O → L) (discern : V → V → Prop) (resolve : L → L → Prop), (∀ (x y : O), stim x = stim y → eye x = eye y) → ∀ (red green a b : O), eye red ≠ eye green → ¬discern (eye a) (eye b) → resolve (lens a) (lens b) → (stim a = stim b → ¬resolve (lens a) (lens b)) → stim red ≠ stim green ∧ stim a ≠ stim b ∧ ¬∀ (x y : O), ¬discern (eye x) (eye y) → stim x = stim y
~~~

现行回译　红、绿的知觉相异，刺激必异。若两物给肉眼的刺激完全相同便不会有镜下可辨的差别，由镜下可辨就知这两个刺激也不同。于是肉眼分辨不出仍可能有刺激上的差别。

**[Read.Russell.moor](systems/parallel/Russell.md#moor)**

~~~text
∀ {A : Type} (a b : A), a ≠ b → ∃ met : Bool → A → Prop, (∀ w, ∃ x, met w x ∧ ∀ y, met w y → y = x) ∧ ¬ ∃ x, ∀ w, met w x
~~~

所读回译　只要有两个不同候选人，就能给出两种情况，各自都恰好遇见一人，却没有哪一人两种情况都遇见。

T04-024　一致　两名候选不同便能安排两个场合。每个场合中所遇者存在且唯一，跨两个场合却不存在共同的所遇者。

T11-031　一致　两种情况各有唯一被遇见者，外层否定再排除一个人两种情况都被遇见，正合中文。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D C : Type} (person met : D → Prop) (state : D → C → Prop) (jones : D), person jones → met jones → (∃ (x : D), person x ∧ met x) ∧ partOf (inCommon person state) (state jones) ∧ (∀ (content : C → Prop), partOf content (inCommon person state) ↔ ∀ (x : D), person x → partOf content (state x)) ∧ ∀ (knowsSome : (D → Prop) → Prop) (everHeard canCite : D → Prop), (∀ (x : D), canCite x → everHeard x) → (knowsSome fun (x : D) => person x ∧ ¬everHeard x) → ¬∀ (p : D → Prop), knowsSome p → ∃ (x : D), canCite x ∧ p x
~~~

现行回译　琼斯是人，遇到他就遇到了人。各次具体判断所共有的内容包含在知道遇到琼斯这件事里。若知道有些人自己从未也永不会听说，而自己举得出的都是听说过的，就不能把举得出某一位当作知道有这类人的必要条件。

**[Read.Russell.orderLoss](systems/parallel/Russell.md#orderloss)**

~~~text
∀ {X Y : Type} (u : X → X → Y) (R : X → X → Prop) (s t : X), u s t = u t s → R s t → ¬ R t s → ¬ ∃ Q : Y → Prop, ∀ x y, R x y ↔ Q (u x y)
~~~

所读回译　只要有一对调换后所成整体相同、关系真假却不同，就不存在一个整体的性质在所有对象对上都给出这个关系。

T04-013　一致　调换两项后整体不变，关系却一真一假。若只查整体的一个性质，两次必同判，故这样的性质不存在。

T09-071　一致　交换顺序后整体未变，整体上的谓词只能给同一真值，因而无法还原这两个次序上一真一假的关系。

现行回译　若两项换位后仍组成原来的整体，且甲大于乙、乙不大于甲，就找不到一种整体的性质，在每一对项上都恰好表示前者大于后者。

**[Read.Russell.orders](systems/parallel/Russell.md#orders)**

~~~text
∀ {X : Type} (U : X → X → Prop) (r : X → Nat), (∀ p q, U p q → r q < r p) → ∀ x, ¬ Needs U x x
~~~

所读回译　每次定义依赖若严格降阶，经一步或更多有限步就不可能又依赖自身。

T02-034　一致　Needs 从一步依赖起算且可有限接续，各步严格降阶，任何非空路径都不能回到自身。

T12-064　一致　依赖链由直接依赖起步，再逐步延长。每条边都严格降阶，任何正长度的有限链都无法回到原来的等级。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (first : Nat) (others apparent : List Nat), let args := first :: others; (∀ (n : Nat), n ∈ args ++ apparent → n < fnOrder args apparent) ∧ (fnOrder args apparent = highest args + 1 ↔ ∀ (n : Nat), n ∈ apparent → n ≤ highest args) ∧ (fnOrder args apparent = highest args + 1 ↔ ∃ (n : Nat), n ∈ args ∧ fnOrder args apparent = n + 1) ∧ fnOrder args apparent = fnOrder (args ++ apparent) []
~~~

现行回译　各变项的阶都低于函数的阶。函数取得单凭自变量就要求的最低阶，当且仅当没有表观变项高过最高阶的自变量。这也等价于有一个自变量的阶恰比函数低一级。把所有表观变项改列为自变量，函数本身的阶不变。

**[Read.Russell.painters](systems/parallel/Russell.md#painters)**

~~~text
∀ {G : Type} (a b : G → Prop), (¬ atLeast a b ∧ ¬ atLeast b a) ↔ (∃ g, b g ∧ ¬ a g) ∧ (∃ g, a g ∧ ¬ b g)
~~~

所读回译　在共同愿望清单上，双方都不能涵盖另一方的成就，恰当双方各有一项对方未实现的愿望。

T06-086　一致　双方互不涵盖等价于各自都能举出一项自己实现、对方未实现的愿望，两个方向的见证分别量化。

T12-065　一致　甲未涵盖乙，便有乙实现而甲未实现的一项。对调双方再取一项，正好给出两个方向都不涵盖的充要条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {G : Type} (intended a b : G → Prop) (picture wealth : G), intended picture → intended wealth → a picture → ¬a wealth → b wealth → ¬b picture → ¬includes (achieved intended a) (achieved intended b) ∧ ¬includes (achieved intended b) (achieved intended a)
~~~

现行回译　只取本来就想实现的效果。前一位实现的愿望没有包含后一位的全部，因为少了致富。后一位也没有包含前一位的全部，因为少了画出好画。

**[Read.Russell.pastAll](systems/parallel/Russell.md#pastall)**

~~~text
let now := fun x : Nat => x = 2 ∨ x = 3; let past := fun x => ∀ y, now y → x < y; let recalled := fun x : Nat => x = 0; (∀ x, recalled x → past x) ∧ (∃ x, past x ∧ ¬recalled x) ∧ ∃ x y, now x ∧ now y ∧ x < y ∧ ¬past x
~~~

所读回译　把二、三划入现在，只有零被记起。记起的都过去，一也过去却没被记起。二早于三，仍在现在。

T05-066　一致　过去须早于二和三，恰有零、一两项。仅零被记起，二虽早于三仍因在现在而不算过去。

T10-074　一致　过去须早于所有现在时刻，故只有零和一过去，其中仅零被记起。二虽比三早，却不早于它自己，故不算过去。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T E : Type} (earlier : E → E → Prop) (present remembered : T → E → Prop), (∀ (x : E), ¬earlier x x) → (∀ (t : T) (x : E), remembered t x → past earlier (present t) x) → ∀ (s t : T) (a b c : E), earlier a b → present s a → present s b → present t b → present t c → remembered t a → ¬together present a c → ((∃ (y : E), present s y ∧ earlier a y) ∧ ¬past earlier (present s) a) ∧ (past earlier (present t) a ∧ ¬present t a) ∧ (present s b ∧ present t b ∧ present s ≠ present t) ∧ ¬∀ (x y z : E), together present x y → together present y z → together present x z
~~~

现行回译　头一段中 A 虽早于 B，仍未过去。按记起的已经过去这一条，第二段中 A 已在整段之前。两段共享 B 而不重合。「同属一个现在」也不传递。

**[Read.Russell.recoveredUse](systems/parallel/Russell.md#recovereduse)**

~~~text
∀ {A : Type} (K W : A → Prop) (a : A), (∀ x, K x ↔ x = a) → (¬ theAuthor K W ↔ theAuthor K (fun x => ¬ W x))
~~~

所读回译　给定恰好一位符合描述者，整句的外否与这唯一的人不明智等价。

T04-017　一致　唯一符合描述者固定为a，原句归结为a明智。整句取否因而等价于仍用该描述断言a不明智。

T10-025　一致　描述恰由 a 满足，内外两种否定都归到 a 不明智。唯一性前提正排除了描述落空或多人符合的情形。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (king wise refers : D → Prop), (¬theOne king wise ↔ (¬∃ (a : D), ∀ (y : D), king y ↔ y = a) ∨ theOne king fun (x : D) => ¬wise x) ∧ ∀ (a : D), (∀ (y : D), king y ↔ y = a) → (∀ (y : D), refers y ↔ y = a) → (theOne king wise ↔ ofReferent refers wise) ∧ (¬theOne king wise ↔ ofReferent refers fun (x : D) => ¬wise x)
~~~

现行回译　「恰有一王且他明智」不真，当且仅当没有恰好一王，或恰有一王而他不明智。若当时恰有一王，这次又恰好指到他，原句和对整句的否定就分别等价于说这位国王明智、不明智。

**[Read.Russell.regain](systems/parallel/Russell.md#regain)**

~~~text
∀ {F A : Type} (v : F → A → Prop) (L : F → Prop), (∀ f, ∃ p, L p ∧ ∀ x, v p x ↔ v f x) ↔ (∀ C : F → Prop, (∀ p q, (∀ x, v p x ↔ v q x) → (C p ↔ C q)) → ∀ f, derived v L C f ↔ C f)
~~~

所读回译　每式有低阶同外延代表，恰好当每一个只看外延的条件改经代表判定都能恢复原值。反向把条件取成恒真即够。

T02-046　一致　右侧只量化同外延时取值一致的条件。取恒真条件，代表判定能恢复真值恰要求每式都有低阶同外延代表。

T08-075　一致　同外延保证条件能在低阶代表间转移。反向取恒真条件，derived 的存在项就直接给出所需代表。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F D : Type} (holds : F → D → Prop) (low ctx : F → Prop), (∀ (f : F), low f → ctx f → derived holds low ctx f) ∧ (∀ (f : F), low f → (∀ (p : F), low p → (∀ (x : D), holds p x ↔ holds f x) → (ctx p ↔ ctx f)) → (derived holds low ctx f ↔ ctx f)) ∧ ∀ (f : F) (q : Prop), (∃ (p : F), low p ∧ ∀ (x : D), holds p x ↔ holds f x) → (∀ (p : F), low p → (∀ (x : D), holds p x ↔ holds f x) → (ctx p ↔ q)) → (derived holds low ctx f ↔ q)
~~~

现行回译　对于谓词性输入，原条件真就能推出衍生条件真。原条件若只依外延而定，二者等价。换阶后若有合格代表，且每个代表满足原条件都与换阶读出的命题 q 等价，衍生条件就与 q 等价。

**[Read.Russell.regress](systems/parallel/Russell.md#regress)**

~~~text
∃ R : Nat → Nat → Prop, (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ (∀ x, ∃ y, R y x) ∧ ¬ ∃ x, ∀ y, ¬ R y x
~~~

所读回译　有传递且无自环的先行关系，每一项都另有先行者，找不到一个完全没有先行者的起点。

T03-011　一致　传递和无自环分别列明。每个 x 都有 y 先于它，因而不存在没有先行者的 x。

T07-059　一致　传递性与无自环分别列出。每项 x 都有 y 在它之前，方向是 R y x，因而不存在无先行者的项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (cause : D → D → Prop) (seen : D → Prop) (god : D), (∀ (x : D), seen x → ∃ (y : D), cause y x) → ((∀ (x : D), ∃ (y : D), cause y x) → (∃ (y : D), cause y god) ∧ ¬∃ (x : D), uncaused cause x) ∧ (uncaused cause god → ¬seen god) ∧ ((¬∀ (x : D), ∃ (y : D), cause y x) ↔ ∃ (x : D), ¬seen x ∧ uncaused cause x)
~~~

现行回译　若一切都有原因，上帝也有原因，便没有无因的第一项。若只保留「所见之物都有原因」，上帝倘无因便在所见范围之外。此时否定「一切都有原因」，恰与承认所见范围外有无因者等价。

**[Read.Russell.scale](systems/parallel/Russell.md#scale)**

~~~text
∀ p q : Nat, p < q → ∃ V : Bool → Bool → Nat, V true false < V true true ∧ V false true < V false false ∧ (∀ w, V w true + V w false = p + q)
~~~

所读回译　给定一低一高两档，总权重相同的两种分法可使两项目的各在一种分法中占先。

T03-048　一致　两种分配都以 p+q 为总重，第一种中真项较重，第二种中假项较重，两个严格不等式方向对应。

T12-010　一致　两种分法各自总额都等于 p+q。两项目在第一种分法中的大小次序到第二种恰好颠倒。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {G : Type} (picture wealth : G) (a b : G → Prop), a picture → ¬a wealth → b wealth → ¬b picture → let wants := fun (g : G) => g = picture ∨ g = wealth; (∀ (g : G), achieved wants a g ↔ g = picture) ∧ (∀ (g : G), achieved wants b g ↔ g = wealth) ∧ achieved wants a ≠ achieved wants b ∧ ∃ (f : { g : G // achieved wants a g } → { g : G // achieved wants b g }), (∀ (x y : { g : G // achieved wants a g }), f x = f y → x = y) ∧ ∀ (y : { g : G // achieved wants b g }), ∃ (x : { g : G // achieved wants a g }), f x = y
~~~

现行回译　只计这两个愿望，前者实现的恰是画好画，后者实现的恰是致富。各人实现的愿望不同，却能一项对一项地配尽。

**[Read.Russell.scott](systems/parallel/Russell.md#scott)**

~~~text
openQuestion (fun s => theAuthor (wroteIn s) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))
~~~

所读回译　把「《威弗利》的唯一作者」放在所问内容中，实际情形下斯科特是唯一作者，另一设想下他不是。若先固定实际的唯一作者，再问斯科特和这位作者是不是同一人，就得不到这一真一假的两个答案。

T06-083　一致　作者随设想改变时同一判断在两处一真一假，先固定实际作者后，内层判断不随设想改变，因而不再开放。

T07-022　一致　描述在问题内时，作者随情形而变，斯科特只在实际情形是唯一作者。先固定作者后，同一判断不再变值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (wrote : D → Prop) (s : D), (holdsTopic wrote (authorship s) ↔ theOne wrote fun (x : D) => s = x) ∧ (holdsTopic wrote (authorship s) ↔ ∀ (y : D), wrote y ↔ y = s) ∧ authorship s ≠ Topic.same s s ∧ ∀ (asks : Topic D → Prop) (a : D), (∀ (y : D), wrote y ↔ y = a) → ((theOne wrote fun (x : D) => asks (Topic.same s x)) ↔ asks (Topic.same s a))
~~~

现行回译　展开式说有人写了此书，凡写了此书的人都是他，斯科特也是他。这恰好说斯科特是唯一作者。整个展开式有别于「斯科特就是斯科特」。若把描述放在所问内容以外，先认定唯一作者为甲，国王所问的就归到斯科特是否是甲。

**[Read.Russell.shades](systems/parallel/Russell.md#shades)**

~~~text
∀ {A C : Type} (S : A → A → Prop) (x y z : A), S x y → S y z → ¬ S x z → ¬ ∃ f : A → C, ∀ a b, S a b ↔ f a = f b
~~~

所读回译　若第一块颜色和第二块不能分辨、第二块和第三块不能分辨，第一块和第三块却能分辨，就没有任何一套色号能做到两块颜色号码相同当且仅当它们不能分辨。

T01-002　一致　前两对不可辨会迫使三个色号相等，与首尾可辨冲突，排除了任何这样的编码。

T08-004　一致　不可分辨若等同于色号相等，前两次相等会使首尾色号相等，同首尾可分辨冲突。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (S : A → A → Prop), (∀ (a : A), S a a) → ∀ (x y z : A), S x y → S y z → ¬S x z → (¬∀ (a b c : A), S a b → S b c → S a c) ∧ x ≠ z ∧ ¬(y = x ∧ y = z) ∧ (¬∀ (a b : A), S a b → a = b) ∧ ∀ (a b : A), a = b → ∀ (c : A), S a c ↔ S b c
~~~

现行回译　不可分辨在这里不传递。两端的色调有别，中间那一色不能同时与两端同一。因而不可分辨不能推出同一。若两色确实同一，拿任何第三色来比，同前者不可分辨就同后者不可分辨，反过来也一样。

**[Read.Russell.stillTrue](systems/parallel/Russell.md#stilltrue)**

~~~text
∃ T K E : Bool → Prop, T true ∧ K false ∧ ¬ E true ∧ (∀ p, K p → T p) ∧ (T true ↔ ∀ p, K p → E p)
~~~

所读回译　两句话都真，第二句已知也有根据。第一句没有这样的根据，且它真当且仅当凡所知都有根据。

T04-044　一致　第二句已知，由所知皆真得其真，再由首句真及末项等价式得其有根据。两句都真也已涵盖所知皆真。

T07-002　一致　首句真，故凡所知都有根据，已知的次句也有根据。两句都真已保证所知皆真，首句无根据另有明文。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P F : Type} (rel : P → F → Prop) (fact experienced : F → Prop), (∀ (f : F), experienced f → fact f) → let verifiable := correspondsTo rel experienced; let trueOf := correspondsTo rel fact; (∀ (p : P), verifiable p → trueOf p) ∧ ∀ (p : P), trueOf p ∧ ¬verifiable p ↔ (∃ (f : F), fact f ∧ rel p f) ∧ ∀ (f : F), fact f → rel p f → ¬experienced f
~~~

现行回译　命题可验证就真。一个命题真而不可验证，当且仅当确有与它相应的事实，而与它相应的事实中没有一项是经验。

**[Read.Russell.stimulus](systems/parallel/Russell.md#stimulus)**

~~~text
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x y → S x' y' → y ≠ y' → x ≠ x'
~~~

所读回译　若每一个左项至多对应一个右项，x 配到 y，x′ 配到 y′，而右边两项相异，那么左边两项也相异。

T02-011　一致　同一左项所配右项必须相同，故两次配得不同的右项时，原来的左项也必有别。

T08-048　一致　若两左项相同，给定的右项唯一性就强制 y 与 y′ 相同，与两右项相异冲突。

现行回译　若每个刺激至多给出一种知觉，x 产生 y，x′ 产生 y′，而 y 与 y′ 不同，x 与 x′ 就一定不同。

**[Read.Russell.threat](systems/parallel/Russell.md#threat)**

~~~text
∃ W U E : Nat → Prop, (∀ i, W i → U i) ∧ (∃ i, W i ∧ U i ∧ E i) ∧ ¬ (∀ i, W i → E i) ∧ ∃ i, ¬ W i ∧ ¬ E i
~~~

所读回译　可以这样安排场景。凡发生世界大战就动用核武器。其中有一场世界大战动用了核武器且出现最坏后果，另有世界大战没有出现最坏后果。还有场景既没有世界大战，也没有出现最坏后果。

T06-049　一致　大战总伴随核武器使用，最坏后果在大战中有一例出现、一例未出现。另有既无大战也无最坏后果的场景。

T10-024　一致　所有大战都使用核武器，但最坏后果在大战中有出现和未出现两例。最后另要求一例无大战也无最坏后果。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (worldWar hydrogenWar used extinction : E → Prop), (∀ (e : E), worldWar e → used e) → (∀ (e : E), hydrogenWar e → used e) → (∃ (e : E), hydrogenWar e ∧ extinction e) → ¬rulesOut hydrogenWar extinction ∧ (∃ (e : E), used e ∧ extinction e) ∧ (∀ (admissible : E → Prop), rulesOut admissible used → rulesOut admissible worldWar ∧ rulesOut admissible hydrogenWar) ∧ ∀ (admissible : E → Prop), (∃ (e : E), admissible e ∧ worldWar e) → ¬rulesOut admissible used
~~~

现行回译　动用氢弹的战争可能使人类灭绝，因而不能担保动用核武器没有这种后果。要确实排除使用核武器，既须排除动用氢弹的战争，又须依决议的判断排除世界大战。只要还容许世界大战，就不能保证不用核武器。

**[Read.Russell.twoTimes](systems/parallel/Russell.md#twotimes)**

~~~text
∀ a u v w : Int, (law a u v w ↔ w = 2*v-u+a) ∧ (law a u v w ↔ u = 2*v-w+a) ∧ ∃ p q, law a p v q ∧ q ≠ w
~~~

所读回译　在所取规律中，知道相邻两次位置，可以向前或向后算出第三次。只给中间一次，即便固定加速度项，仍能找到不同于指定末项的解。

T03-003　一致　固定加速度和相邻两项可分别解出首项或末项。只固定中项时，另有解的末项能避开任给的 w。

T08-017　一致　规律分别解出末项和首项。只固定中项与加速度时，可另取首项使末项不同于指定的 w。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {H T X B M : Type} (config : H → T → X) (i j : T) (solve : X → X → T → X), (∀ (h : H) (t : T), config h t = solve (config h i) (config h j) t) → (determines config fun (t : T) => t = i ∨ t = j) ∧ ∀ (brain : X → B) (mind : B → M), (∀ (x y : X), brain x = brain y → x = y) → (∀ (x y : B), mind x = mind y → x = y) → ∀ (dates : T → Prop), determines config dates → ∀ (h k : H), (∀ (t : T), dates t → mind (brain (config h t)) = mind (brain (config k t))) → ∀ (t : T), (config h t, mind (brain (config h t))) = (config k t, mind (brain (config k t)))
~~~

现行回译　依同一规律，两时刻的位形相同，任一时刻的位形就相同。再取足以决定物质世界历程的一组时刻。若某人在两段历程中的心态在这些时刻分别相同，便可逐次认回相同的脑状态，再认回相同的物质状态。两段历程在任一时刻的物质状态与此人的心态便都相同。

**[Read.Russell.unobserved](systems/parallel/Russell.md#unobserved)**

~~~text
∀ {X : Type} (O : X → Prop) (v : X → Bool), (∀ w, fits O v w → ∀ i, v i = w i) ↔ ∀ i, O i
~~~

所读回译　允许所有二值分配时，只凭已观察各处的值就能唯一确定整份分配，恰在处处都已观察时。

T04-085　一致　候选分配只需在已观察处相合。若漏掉一处就能翻转该处二值，故所有相合分配逐点相同恰需观察全部位置。

T10-003　一致　fits 只在观察点要求一致，结论把一致推广到全域。漏看一处就可单独翻转该处的布尔值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A V P : Type} (view : A → V) (perceives : P → V → Prop) (correlates : A → A → Prop), (∀ (x y : A), correlates x y → correlates y x) → (∀ (x y z : A), correlates x y → correlates y z → correlates x z) → ∀ (a b c : A) (p q : P), perceives p (view a) → perceives q (view b) → correlates a b → correlates a c → (∀ (r : P), ¬perceives r (view c)) → correlates a = correlates b ∧ seesAspect view perceives p (correlates a) ∧ seesAspect view perceives q (correlates a) ∧ correlates a c ∧ (¬∃ (r : P), perceives r (view c)) ∧ (fun (x : A) => correlates a x ∧ ∃ (r : P), perceives r (view x)) ≠ correlates a
~~~

现行回译　若相配关系可倒转且能接续，两位观察者各见相配的一面，从哪一面出发都得到同一系统。若另有相配的一面，而无人从那个位置看，这一面仍属于系统，只收实际见到的面貌就会漏掉它。

**[Read.Russell.wholeReturn](systems/parallel/Russell.md#wholereturn)**

~~~text
∀ (T E : Type) (atTime : T → E → Prop) (earlier : T → T → Prop), (∃ R : (E → Prop) → (E → Prop) → Prop, (∀ I, ¬R I I) ∧ ∀ s t, earlier s t → R (atTime s) (atTime t)) ↔ ∀ s t, earlier s t → ∃ x, ¬(atTime s x ↔ atTime t x)
~~~

所读回译　可以只据两次的成员类给出一条无自环而保留每次在先的关系，当且仅当凡有先后的两次至少有一个成员不同。

T02-007　一致　关系只以两次的成员类为参数。先后两次若成员完全一致便成自环，右侧逐对排除此情形。

T11-099　一致　无自环关系若保留每次先后，先后的成员类必有差异。反取成员类不等为关系即可满足这两项要求。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (overlap before : E → E → Prop), (∀ (x : E), overlap x x) → (∀ (x y : E), overlap x y → overlap y x) → (∀ (x y : E), before x y → ¬overlap x y) → (∀ (x y z : E), before x y → before y z → before x z) → (∀ (x y : E), ¬overlap x y → before x y ∨ before y x) → (∀ (c b d : E), overlap c b → before c d → ∃ (e : E), earlyPart overlap before e b ∧ before e d) → (∀ (i j : E → Prop), (∀ (x : E), i x ↔ j x) → ¬∃ (r : (E → Prop) → (E → Prop) → Prop), (∀ (k : E → Prop), ¬r k k) ∧ r i j) ∧ orderedInstants overlap before ∧ ∀ (b : E), instant overlap (beginning overlap before b) ∧ beginning overlap before b b
~~~

现行回译　逐件相同的两组，无法由不许一组早于自身的关系区分先后。用事件的完全在先来比较瞬间，便没有瞬间早于自身，不同瞬间能比较，先后能够传递。每件事都在某一瞬间，取这件事的开始即可。

**[Read.Russell.wording](systems/parallel/Russell.md#wording)**

~~~text
∃ v : Bool → Unit → Prop, ∃ C : Bool → Prop, (∀ a, v true a ↔ v false a) ∧ derived v (fun _ => True) C false ∧ ¬ C false
~~~

所读回译　有两种写法，对唯一对象是否适用，两者判断相同。两种写法都可充当代表。第二种有同外延的代表能通过检查，自己却通不过。

T02-001　一致　两个布尔值都能作代表，对唯一对象同真同假。第二式自身不合 C，却有合 C 的同外延代表。

T11-018　一致　两写法对唯一对象同判，代表资格对二者开放。第二式有合格代表，自己却不满足检查条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F D : Type} (holds : F → D → Prop) (low strange : F → Prop) (claim named : F) (cook peary : D), cook ≠ peary → (∀ (x : D), holds named x ↔ x = cook ∨ x = peary) → (∀ (x : D), holds claim x ↔ holds named x) → exactlyTwo (holds claim) ∧ exactlyTwo (holds named) ∧ (derived holds low strange claim ↔ derived holds low strange named) ∧ (low claim → strange claim → ¬strange named → derived holds low strange named ∧ ¬strange named)
~~~

现行回译　若库克和皮里是两个人，且自称到过北极的白人恰是这两人，两种说法便都恰有两人满足。衍生的巧合判断对两式相同。若第一式可作代表，且直接说巧合时前真后假，第二式的衍生判断就真，直接判断却假。

**[Read.Spinoza.boundedVariation](systems/parallel/Spinoza.md#boundedvariation)**

~~~text
(∀ i : Nat, 0 < i+1 ∧ i+1 < i+2) ∧ (∀ i j : Nat, i < j ↔ (i+1)*(j+2) < (j+1)*(i+2))
~~~

所读回译　由自然数编出严格递增的分数，每项都在零一之间。交叉相乘正好保留编号的严格次序。

T06-092　一致　每项以编号加一为分子、编号加二为分母，分子为正且小于分母。交叉乘积的严格次序与编号次序互推。

T09-036　一致　每个分子 i＋1 都为正且小于分母 i＋2。两个分数的交叉积严格有序，恰好对应其编号严格有序。

现行回译　取自然数 i，对应分数 (i+1)/(i+2)。各项都在零与一之间。两项交叉相乘，便看出编号较大的那项严格较大。

**[Read.Spinoza.child](systems/parallel/Spinoza.md#child)**

~~~text
∃ P D C : Bool → Prop, (∀ i, C i → ¬ D i) ∧ (∃ i, P i ∧ ¬ D i ∧ ¬ C i) ∧ (∃ i, P i ∧ C i) ∧ ¬ (∀ i, ¬ D i → C i)
~~~

所读回译　在场表象可伴随确信，也可既不疑又不确信。虽有确信可免疑，由不疑倒推确信不成立。

T05-037　一致　确信排除怀疑，在场表象有确信和既不疑也不确信两种实例，后者否定从不疑反推确信。

T12-070　一致　两种情形各有在场表象，一种另有确信，另一种既不疑也不确信。后者正好推翻由免疑到确信的反推。

现行回译　可以让两例都把某物看作在场，一例确信，一例既未怀疑也未确信。即便确信总能排除怀疑，仍无法从没有怀疑推出确信。

**[Read.Spinoza.council](systems/parallel/Spinoza.md#council)**

~~~text
∀ k n : Nat, (∃ tally : List Nat, tally.length = k ∧ votes tally = n ∧ ∀ m, m ∈ tally → m < 100) ↔ n ≤ 99*k
~~~

所读回译　有 k 项意见、共投 n 票，存在分票使各案全不到一百票，恰在 n 不超过 99k 时。

T04-045　一致　列长和票数总和分别固定为k和n，每项少于一百即至多九十九，能如此分配与总数不超过九十九乘k等价。

T10-089　一致　列表长度为意见数，元素总和是票数。每项至多九十九，能否分配只取决于总票数是否不超过九十九乘项数。

现行回译　有 k 项意见，共投 n 票。若各案全落选，最多合计 99k 票。反过来，只要不超过 99k，就能逐案至多分九十九票，分完后仍无一案入选。

**[Read.Spinoza.dan](systems/parallel/Spinoza.md#dan)**

~~~text
∀ d n t : Nat, d < n → n ≤ t → d < t ∧ (∃ s : Nat, s ≤ d ∧ s < t) ∧ ¬ (∀ s, s ≤ t → d < s)
~~~

所读回译　设地名出现于摩西死后，现有措辞不早于命名，则措辞在摩西死后。仍有不晚于摩西死期的年代可供较早材料取用，不能把不晚于现有措辞的年代一律置于摩西死后。

T04-072　一致　死期早于命名，命名不晚于措辞。取死期本身就给出一个早于措辞且不在死后的年代，足以排除一律晚出的判断。

T08-081　一致　死期早于命名，命名不晚于措辞，故措辞晚于死期。取死期本身就能反驳所有较早年代都在死后的说法。

现行回译　设摩西去世在 d，命名在 n，现有措辞形成于 t。若 d 早于 n，t 又不早于 n，现有措辞便在摩西死后。较早材料的年代仍可以取 d 或更早。

**[Read.Spinoza.deeds](systems/parallel/Spinoza.md#deeds)**

~~~text
∀ {P : Type} (W F D : P → Prop), (∀ p, W p → F p) → ∀ a b, W a → W b → D a → ¬ D b → F a ∧ F b ∧ ¬ (∀ p q, F p → F q → (D p ↔ D q))
~~~

所读回译　若此种善行足以认定信仰，两人具此行为但对一个解释分歧，则两人都可认定为信者，不能要求所有信者对此解释同意。

T01-071　一致　善行使两人都满足信者判准，其中一人接受该解释、另一人不接受，直接否定所有信者同判。

T10-026　一致　善行分别保证两人有信仰，其中一人采纳该解释而另一人不采纳，故信者在此项上并非一律同判。

现行回译　给定善行足以表明信仰，若两人都有善行，却只有一人接受某项解释，那么两人都有信仰，信者中也就有对这项解释意见不一的。

**[Read.Spinoza.exclusion](systems/parallel/Spinoza.md#exclusion)**

~~~text
∃ E : Bool → Prop, ∃ A R : Bool → Nat → Prop, (∀ i j, R i j ↔ E i ∧ A i j) ∧ (∀ i j, ¬ R i j) ∧ E true ∧ ¬ E false ∧ ¬ (∀ i, E i → ∃ j, R i j)
~~~

所读回译　可设两种情形。每一处有男女共同执政当且仅当能力相当且准许参与。两种情形都处处没有共同执政，其中一种能力相当，另一种不相当。能力相当不保证有某处共同执政。

T06-008　一致　逐处共治等价于能力相当且获准。两种情形都无共治，恰有一种能力相当，足以否定全称保证。

T12-076　一致　共同执政逐处等价于能力相当并获准。两种情形中仅一种能力相当，却都没有共同执政，故能力相当仍不足以保证共治。

现行回译　设某地出现男女共治恰须既有相当的能力又有参与机会。可举两例，处处都未共治，一例能力相当，一例能力不相当。由能力相当未必能推出总有一处共治。

**[Read.Spinoza.externalLimit](systems/parallel/Spinoza.md#externallimit)**

~~~text
∃ L : Nat → Nat → Prop, (∀ n, ∃ x, L x n) ∧ (∀ x, L x 0 ∧ ∃ t, ∀ n, t ≤ n → ¬ L x n) ∧ ¬ ∃ x, ∀ n, L x n
~~~

所读回译　可作一族记录。每一时刻都有一物在。每一物在起点都在，后来各有一个时刻，自那时起它永久不在。没有一物从头到尾始终都在。

T02-081　一致　每时有物不要求总是同一物。每物起初都在，永久退出的起点可因物而异，最后排除始终在场者。

T08-035　一致　每物都在零时出现，且各有自己的永久消失时刻。逐时有物与没有一物始终在场可以并存。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ A D : Nat → Prop, A 0 → (∀ t, A t → ¬ D t → A (t + 1)) → ∀ n, (∀ t, t < n → ¬ D t) → A n
~~~

现行回译　固定同一物。若它起初存在，在任一步存在而未遭外因毁灭就能延续到下一步，那么任给一步，只要在此以前没有一次遭外因毁灭，它在这一步就仍存在。

**[Read.Spinoza.inspectors](systems/parallel/Spinoza.md#inspectors)**

~~~text
∀ m p s : Nat, m ≤ 50*p → p ≤ 50*s → m ≤ 2500*s ∧ ¬ (∀ a b c : Nat, a ≤ 50*b → a ≤ 2500*c → b ≤ 50*c)
~~~

所读回译　若两层下限均满足，则每两千五百人至少有一监督者。总比例和第一层都合格仍不足以保证第二层处处合格。

T02-037　一致　逐层乘五十得总数上限为监督者数的二千五百倍。末项明确否定由总比例和第一层反推第二层。

T10-086　一致　两层每五十配一可合成每两千五百配一。末项否定的是由第一层和总比例反推第二层的普遍有效性。

现行回译　两层比例各取每五十人至少一名，合起来每两千五百名民众至少有一名监督官。若民众两千五百、贵族五十一、监督官一名，贵族对民众、监督官对民众的比例都够了，监督官对贵族的比例仍然不够。

**[Read.Spinoza.ownJudgment](systems/parallel/Spinoza.md#ownjudgment)**

~~~text
∃ (O : Bool → Nat × Nat) (f : Bool → Bool), (∀ i, O i = (1,1)) ∧ (∀ i, f (!i) = !(f i)) ∧ ¬ ∃ g : Nat × Nat → Bool, ∀ i, f i = g (O i)
~~~

所读回译　外部呈现始终是均衡的一对，仍可让内在分别对调时选择也对调，选择便不能只是外部呈现的函数。

T05-070　一致　外部两格恒为一，翻转内在状态必翻转选择，故相同外部输入无法经同一函数给出两种选择。

T12-028　一致　两状态的外部记录都固定在同一均衡对，翻转状态却令选择翻转。任何只读该对的函数都无法同时给出两种选择。

现行回译　外面的两项在两种情形下都一样。另给两种不同的内在条件，令它们对调时选择也对调。这样就无法只从外在两项推出所作的选择。

**[Read.Spinoza.privation](systems/parallel/Spinoza.md#privation)**

~~~text
∀ {X : Type} (V : X → Prop) (x y z : X), ¬ V x → V y → ¬ V z → deprived V y x ∧ ¬ deprived V z x ∧ ¬ ∃ P : X → Prop, ∀ s, P x ↔ deprived V s x
~~~

所读回译　现在看不见，过去看得见，石头也看不见。以过去与以石头作比较，对当下是否欠缺得到不同的判断。只标现在一项无法对齐所有比较。

T01-007　一致　当下固定为看不见，参照项能否看见决定欠缺与否，故只给当下标一个值无法兼顾两次比较。

T12-012　一致　欠缺要求标准看得见而当下看不见。标准由过去换成石头就变了真值，只给当下一个固定判断无法兼顾。

现行回译　失明者现在看不见，过去看得见，石头也看不见。把欠缺暂定为「所比者有、眼下没有」，同从前相比就有欠缺，同石头相比则没有。单凭现在的状况不能兼顾两次比较。

**[Read.Spinoza.propheticSigns](systems/parallel/Spinoza.md#propheticsigns)**

~~~text
∀ {P S : Type} (A : P → S → Prop) (p q : P) (s : S), A p s → ¬ A q s → (¬ ∃ F : S → Prop, ∀ i t, A i t ↔ F t) ∧ ∀ b : Bool, ∃ R : Bool → Bool → Prop, R false false ∧ ¬ R true false ∧ (∀ i, ∃ t, R i t) ∧ ((∃ t, ∀ i, R i t) ↔ b = true)
~~~

所读回译　同一记号使甲确信却不能使乙确信，就无法仅凭记号判定其效力。在两人各有使自己确信的记号时，保留上述差异，另一记号仍可以对双方都有效，也可以只对乙有效。

T01-093　一致　原记号对甲乙效力相反，排除仅按记号判定。两记号模型中乙须靠另一记号，甲能否也靠它恰可分别安排。

T11-067　一致　第一记号只对甲有效，乙必须靠第二记号。共同有效记号存在与否，正由第二记号是否也对甲有效决定。

现行回译　若同一记号使甲确信却说服不了乙，就无法只凭记号判定效力。另造两组例子，每组两人、两种记号。第一种都只对甲有效。第二种可以只对乙有效，也可以对双方都有效。

**[Read.Spinoza.quiet](systems/parallel/Spinoza.md#quiet)**

~~~text
∃ A C : Bool → Bool → Prop, (∀ s, ¬ A s true ∧ C s true) ∧ (∀ t, C true t) ∧ ¬ C false false ∧ ¬ A false false
~~~

所读回译　可设两城，在威胁下都不拿武器并且遵行决定。一城去掉威胁仍遵行，另一城不再遵行却也没有拿起武器。

T06-044　一致　有威胁时两城都遵行且不持械，撤去威胁后一城仍遵行，另一城既不遵行也不持械。

T08-024　一致　有威胁时两城都遵行且不武装。无威胁时一城继续遵行，另一城既不遵行也不武装。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {C : Type} (W P F : C → Prop), (∀ c, P c → F c) → (∃ c, W c ∧ ¬ F c) → (∃ c, W c ∧ ¬ P c) ∧ ¬ (∀ c, W c → P c)
~~~

现行回译　若和平须出于心灵的坚毅，且有一城虽无战争却缺少这种坚毅，就有无战争而未得和平的城，也就不能从无战争一概推出和平。

**[Read.Spinoza.repeal](systems/parallel/Spinoza.md#repeal)**

~~~text
∀ (A C : Nat → Prop) (r d : Nat), r < d → A r → (∀ t, t < d → C t) → ¬ C d → (∃ t, A t ∧ C t) ∧ (∀ t, ¬ C t → d ≤ t) ∧ ¬ (∀ t, C t)
~~~

所读回译　设提议早于决定，决定前遵行旧规定，决定时已不照旧办。则有人提议时仍遵行旧规定，凡未遵行的时刻都不早于决定，也非永远照旧办。

T05-030　一致　提议时刻早于决定，故正是提议与遵行共现的见证，决定时不遵行也排除了始终遵行。

T09-020　一致　提议时刻早于决定，故提议和遵行同刻发生。决定前全遵行，决定时不再遵行，给出时间下界和反例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (A P C : T → Prop), (∃ t, A t ∧ P t) → (∀ t, P t → C t) → ∃ t, A t ∧ P t ∧ C t
~~~

现行回译　若公民在某一时刻提请废除一项法律，当时尚待裁决，而他在这段待决期间始终遵守这项法律，就有一个待决时刻，他提出废法意见，同时遵守该法。

**[Read.Velleman.aim](systems/parallel/Velleman.md#aim)**

~~~text
∀ {S : Type} (d : S → Bool) (imagineGoal : S → Prop), (∀ s, ¬imagineGoal s) → (∃ s t, d s ≠ d t) → (∃ act, Directed d act ∧ ¬∃ s, imagineGoal s) ∧ ∀ act, Directed d act → ¬∃ k, ∀ s, act s = k
~~~

所读回译　假定每个场合都未另行表象「理解」这一目标，且有两个场合的自我描述不同。就有一种能逐处符合描述的行动安排，仍没有哪个场合表象了该目标。凡逐处相符的安排，动作都不会处处固定不变。

T02-095　一致　描述已在两处不同，逐点符合便满足定向条件且不可能为常值。取描述本身作行动仍无任何目标表象。

T12-029　一致　自我描述已有两处不同，逐处照做便得到相符行动，且没有目标表象。每个相符安排都继承那两处差异。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D X : Type} (release directs represents : D → X → Prop) (d : D) (u : X), (∀ x, release d x → directs d x) → release d u → ¬ represents d u → directs d u ∧ ∃ x, directs d x ∧ ¬ represents d x
~~~

现行回译　若驱力因某种结果而得到满足，这结果便是该驱力所指的目的。若理解解除求知驱力带来的不安，而驱力没有把理解表象为要实现的目标，就有一种目的由驱力给出，驱力本身却未表象这个目标。

**[Read.Velleman.alongside](systems/parallel/Velleman.md#alongside)**

~~~text
∀ {A T : Type} (attend : A → T → Prop) (a b : A) (i j : T), i ≠ j → (∀ t, attend a t ↔ t = i) → (∀ t, attend b t ↔ t = j) → a ≠ b ∧ ¬(∃ t, attend a t ∧ attend b t) ∧ ∃ aware : A → A → Prop, aware a b ∧ aware b a
~~~

所读回译　二人各自只专注于不同的一项，因而不是同一主体也没有共同专注的对象。另记彼此在场的意识仍相容。

T02-088　一致　两人的专注范围分别恰为不同单项，排除同一主体和共同对象。另可取一关系使双方彼此意识到对方。

T09-013　一致　专注对象各成一个单项且互异，排除主体同一和对象共有。彼此意识另由一个可双向成立的关系表示。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (aware : P → Prop → Prop) (present : P → Prop) (canKeepCompany : P → P → Prop) (child parents : P), aware child (aware parents (present child)) → (aware child (aware parents (present child)) → aware child (present child)) → (aware child (present child) → canKeepCompany child child) → aware child (present child) ∧ canKeepCompany child child
~~~

现行回译　若孩子意识到父母正意识到他在场，这份察觉能使他注意到自己在场，而能这样意识到自己又让他学会陪伴自己，那么他既意识到自己在那里，也能够自己陪伴自己。

**[Read.Velleman.ascent](systems/parallel/Velleman.md#ascent)**

~~~text
∀ l h : Nat, l < h → ∃ a b : Life, total a = total b ∧ climbs a ∧ ¬climbs b ∧ ¬∃ p : Nat → Prop, ∀ z, climbs z ↔ p (total z)
~~~

所读回译　总和相同的两段人生可以一段上升、一段下降。只读总和不能判断是否上升。

T05-008　一致　取先低后高及先高后低两段即有同和异向，下降是后一段不上升的一种合格取法。

T09-046　一致　高低两值前后对调，便是同和而一升一降的可行例子。公式对后一段只要求未上升，下降作为见证符合这一要求。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {V : Type} (assess : Nat → Nat → V) (low high : Nat), low < high → assess low high ≠ assess high low → (low,high) ≠ (high,low) ∧ low + high = high + low ∧ ¬ ∃ rate : Nat → V, ∀ x y, assess x y = rate (x + y)
~~~

现行回译　一段人生先苦后甜，另一段先甜后苦。两段各期加总相同。若对两段人生的总评有别，那么这项评价就无法单由各期之和给出。

**[Read.Velleman.awards](systems/parallel/Velleman.md#awards)**

~~~text
∀ {U : Type} (grant visit : U → Prop), (∃ u, grant u) → (∃ u, visit u) → (∀ u, grant u → ¬visit u) → (∀ g : Bool, ∃ u, if g then grant u else visit u) ∧ ¬∃ u, ∀ g : Bool, if g then grant u else visit u
~~~

所读回译　假定两项各有取得的可能，得到研究奖助的场合都得不到访问教职。于是先挑任一项，都能找到实现的场合，却没有一个场合能使两项同时实现。

T03-013　一致　奖助与访问各有实例且互斥，所以先定项目可再选场合，先定一个场合却无法同时满足两项。

T10-069　一致　两种取得方式各有见证又互斥，故可以随选项分别找场合。若改成先固定一个场合，就无法同时满足两项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A W : Type} (goal plan : A → Prop) (gets : W → A → Prop) (f v : A), goal f → goal v → (∀ w, gets w f → ¬ gets w v) → (∀ x y, plan x → plan y → ∃ w, gets w x ∧ gets w y) → (goal f ∧ goal v) ∧ ¬ (plan f ∧ plan v)
~~~

现行回译　若更新履历为的是争取两项机会，申请人明知两项不能兼得，理性的计划又只容许把能同时实现的结果一起定下来，那么两项可以同是他的目标，却不能同是他已经定下要取得的结果。

**[Read.Velleman.beforeBirth](systems/parallel/Velleman.md#beforebirth)**

~~~text
∀ {S I : Type} (person : S → I) (prior : S → Prop) (link : S → S → Prop) (a b : S), person a = person b → (∀ z, prior z → link z a → ¬link z b) → ¬Lost prior link a b ∧ ¬(∀ x y, person x = person y → Lost prior link x y)
~~~

所读回译　两种后来的经历归于同一人。若分歧之前无人同时有通向二者的第一人称联系，便不能仅凭同人判有这类被剥夺者。

T03-069　一致　Lost 要求同一个早先者同时通向两段经历。前提排除此见证，这对同人经历也就反驳了普遍的同人推断。

T11-014　一致　没有先前者同时联系这两段经历，正好排除这对的 Lost，且它们同人，足以否定同人一律有此联系。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S P : Type} (person : S → P) (thenSelf : S → Prop) (foresees deprived : S → S → Prop) (a b : S) (resentmentGrounded : Prop), person a = person b → (∀ z, ¬ thenSelf z) → (resentmentGrounded → LostFuture thenSelf foresees deprived a b) → person a = person b ∧ ¬ LostFuture thenSelf foresees deprived a b ∧ ¬ resentmentGrounded
~~~

现行回译　若因过去的行为而有理由怨恨，须有一个当时的自我，能够展望实际与另一个可能的将来，又被剥夺后一种前程。若有关行为发生在出生以前，当时还没有这样的过去自我，即便两种历史中出生的人数上同一，也找不到这样一份损失，因而无从据此怨恨。

**[Read.Velleman.bothSpeak](systems/parallel/Velleman.md#bothspeak)**

~~~text
∀ a b : Int, ∀ x y : Bool, StablePair a b x y ↔ x = true ∧ y = true
~~~

所读回译　固定双方基准刑期，谁都不能单方面改成更短刑期，恰在两人都供述时。

T02-057　一致　两组不等式各固定对方的选择，逐一排除本人单独改选可缩短刑期的情形，恰好要求双方供述。

T09-038　一致　稳定条件逐方固定对手并比较自己所有改选的刑期。双向式把无人能单独缩短刑期恰限于双方供述。

现行回译　即使两人原定的刑期不同，双方都不能靠自己改口再减刑，也恰好只在两人都供述时成立。

**[Read.Velleman.brave](systems/parallel/Velleman.md#brave)**

~~~text
∃ f g : Bool → Bool, f false = g false ∧ CatchesUp f ∧ ¬ CatchesUp g ∧ ¬ ∃ j : Bool → Prop, ∀ k, CatchesUp k ↔ j (k false)
~~~

所读回译　可以有两种反应，在没有采用新自我描述时相同。一种会在采用后做到，另一种做不到。原来的一条记录不能担保能否做到。

T06-085　一致　两种反应在未采用时同为否，采用后只有一种转为肯定。故只看未采用时的记录，不能对所有反应判定是否做到。

T12-046　一致　两种反应在未采用时同为假，采用后才一真一假。两者的旧记录相同，任何只查该记录的判定都会漏掉差异。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (rely enact acquireThrough notice : T → Prop) (past now : T), rely past → MadeGood enact acquireThrough past → rely now → ¬ enact now → ¬ notice now → past ≠ now ∧ (∃ t, rely t ∧ MadeGood enact acquireThrough t) ∧ (rely now ∧ ¬ MadeGood enact acquireThrough now ∧ ¬ notice now)
~~~

现行回译　若一向有过凭着自我设想去做并由此养成相应性情的经验，这回仍指望如此，却没能照着做，又没发觉自己做不到，那么这回有别于往日的成功。这回虽仍有所期待，却既没能通过实行而使设想应验，也没觉察到这项落空。

**[Read.Velleman.careers](systems/parallel/Velleman.md#careers)**

~~~text
∀ {T : Type} (v : Life → T), (∃ f : Nat → Nat → T, ∀ l, v l = f l.early l.later) ↔ ∀ i j, v ⟨i,j,true⟩ = v ⟨i,j,false⟩
~~~

所读回译　在只再区分成就是否与前期努力相连的三项记录中，评价仅靠两期福祉就能给出，恰好要求无论两期各值如何都忽略那项联系。

T01-019　一致　固定早晚两期数值后，改变是否由努力取得这一位不改变评价，正是能用两期数值定义评价的条件。

T08-008　一致　固定两期福祉，切换 earned 的真假总不改评价，恰好可把评价写成前两项的函数。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {L T W V : Type} (profile : L → T → W) (worth : L → V) (election lottery : L), (∀ t, profile election t = profile lottery t) → worth election ≠ worth lottery → ¬ ∃ rate : (T → W) → V, ∀ l, worth l = rate (profile l)
~~~

现行回译　若当选与中奖这两段人生逐时的福祉相同，整体评价却有别，那么即便保留各个时刻的次序，单靠每个时刻过得怎样也不能给出这两次评价。

**[Read.Velleman.considered](systems/parallel/Velleman.md#considered)**

~~~text
∀ {A : Type} (menu done : A → Prop), (∀ p q, Tests done p q → Tests menu p q) ↔ ∀ a, menu a → done a
~~~

所读回译　只检验已经选定的项目就能代替对所有备选作检验，对任意条件和判断都可靠，恰在没有一个备选漏查时。

T06-006　一致　替代的方向是已选项目检验通过就推出全体备选通过，对一切条件和判断成立等价于备选全被覆盖。

T08-050　一致　对任意条件和判断，从已选域检验推出备选域检验，恰要求每个备选都在已选域内。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (weigh aimAt act sense : A → Prop), (∀ a, weigh a → aimAt a) → (∀ a, aimAt a → act a → sense a) → (∃ a, weigh a ∧ ¬ sense a) → (∃ b, weigh b ∧ act b) → ∃ a b, a ≠ b ∧ (weigh a ∧ aimAt a ∧ ¬ sense a ∧ ¬ act a) ∧ (weigh b ∧ aimAt b ∧ act b ∧ sense b)
~~~

现行回译　若审议中的各项做法都受这一目的约束，行动者也依此而行，且有一项说不通、另有一项实际选来做，那么可以指出两项不同的做法。前一项已受目的约束而未做，后一项已受目的约束，做了而且做得说得通。

**[Read.Velleman.disgust](systems/parallel/Velleman.md#disgust)**

~~~text
∀ s i m : Prop, (LaughFits s i False ∧ ¬ LaughFits s i m ↔ s ∧ ¬i ∧ ¬¬m) ∧ (i → ¬∃ d, LaughFits s i d)
~~~

所读回译　在这个阻断模型里，移去晚餐因素后笑才合适，恰在已有可笑处、笑话本身无令人恶心处、且不能否认晚餐干扰时。若令人作呕的正是笑话，换餐也无用。

T04-091　一致　移去晚餐干扰后才适合笑，右侧保留了对干扰的双重否定。若笑话自身令人作呕，任何晚餐取值都无济于事。

T07-094　一致　去掉晚餐干扰后笑才合适，说明笑话可笑且本身不令人作呕，又不能否认晚餐有干扰。若笑话本身令人作呕，换餐也无用。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {F : Type} (regular intrinsic : F → Prop) (meal joke : F) (makesSense : (F → Prop) → Prop) (funny : Prop), regular meal → ¬ intrinsic meal → intrinsic joke → (funny → makesSense (Retained regular intrinsic)) → (Retained regular intrinsic joke → ¬ makesSense (Retained regular intrinsic)) → ¬ Retained regular intrinsic meal ∧ Retained regular intrinsic joke ∧ ¬ funny
~~~

现行回译　只扣去有规律地影响多种反应且不属于笑话本身的因素。若饭菜引起的反感合乎这两项，另一份反感出自笑话本身，前者便可扣去，后者仍须计入。就所举笑话而言，若计入后者便使发笑说不通，而笑话本身好笑要求扣除干扰后发笑仍说得通，那么这则笑话本身便不好笑。

**[Read.Velleman.distinction](systems/parallel/Velleman.md#distinction)**

~~~text
∀ {A R : Type} (does : A → R → Prop) (asks : R → R) (a : A) (r : R), does a r → ((∀ avow, LivesRole does avow asks a r ↔ avow a r) ↔ asks r = r)
~~~

所读回译　在已经做出相应行为时，对任意承诺记录，角色条件都与承担该角色相同，恰好要求所指回的是本角色。

T03-034　一致　已有行为时，角色条件只余对所指角色的承诺。它对任意承诺记录都等同于承担本角色，恰须指回自身。

T10-004　一致　已有相应行为后，角色条件只剩承诺所指的角色。任意承诺记录均与承诺 r 同判，恰须指回 r。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A R : Type} (perform commit genuine : A → R → Prop) (movedBy : A → R → R → Prop) (a : A) (r : R), (∀ x s, genuine x s → OutOf perform movedBy x s) → (∀ x s t, movedBy x s t → commit x t) → (genuine a r → commit a r ∧ movedBy a r r) ∧ (perform a r ∧ ¬ movedBy a r r → ¬ genuine a r)
~~~

现行回译　若真正履行角色要求照角色的规定行事，并且至少部分出于担任同一角色的承诺，所据的承诺又确已作出，那么真正履行者既承担这角色，也因此而行动。即使举止已经相合，倘若举止全然不出于这份承诺，仍未达到这个要求。

**[Read.Velleman.diversion](systems/parallel/Velleman.md#diversion)**

~~~text
∃ f g : Bool → Bool → Bool, (∀ e, f true e = g true e) ∧ f true true = true ∧ Revises f ∧ ¬Revises g ∧ ¬∃ p : (Bool → Bool) → Prop, ∀ h, Revises h ↔ p (h true)
~~~

所读回译　有干扰时两套反应逐项相同，明有反证也照旧坚持。只在去除干扰时才显示其中一套能改。观察受阻一栏不足以分辨。

T02-047　一致　干扰时两反应完全相同且有反证仍坚持，去干扰后仅一套符合修正条件，因此无法从干扰栏判别。

T10-046　一致　有干扰时两函数在有无反证两项上都相同，有反证仍坚持。撤去干扰仅一套符合修正条件，故受阻记录不足以判别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (tracks diverted : A → Prop) (belief fantasy : A), (∀ x, diverted x → tracks x) → diverted belief → ¬ tracks fantasy → (diverted belief ∧ tracks belief) ∧ ¬ diverted fantasy
~~~

现行回译　若唯有原本有追踪真相倾向的态度才可能受到误导，偏见使这份信念偏离真相，而幻想并无追踪真相的倾向，那么信念虽已偏离，仍有这份倾向。幻想无从在这个意义上受到误导。

**[Read.Velleman.exchange](systems/parallel/Velleman.md#exchange)**

~~~text
∃ x y : Bool → Bool → Prop, (∀ a, x a a ∧ y a a) ∧ (∀ a b, x a b → y a b) ∧ ¬Both x true false ∧ Both y true false ∧ ¬∃ test : (Bool → Prop) → Prop, ∀ r, Both r true false ↔ test (fun i => r i i)
~~~

所读回译　两人的自我理解都没变，每一项原能理解的都保留，相互理解仍能从无到有。只读各自能否理解自己，判不了双方能否相互理解。

T03-006　一致　两关系的对角项全真，旧关系逐项包含于新关系，双向理解却由假变真，故仅查对角项无法判定。

T10-016　一致　两人原有的自我理解在两次都保留，原有关系也都延续。双向理解由无到有，足以排除只读对角线的判法。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {C G : Type} (aims : C → G → Prop) (needs : G → G → Prop) (better ahead : C → C → G → Prop) (social shared : G) (a b : C), (∀ c, aims c social) → needs social shared → (∀ c x y, aims c x → needs x y → aims c y) → (∀ x, (∀ c, aims c x) → better a b x → ahead a b x) → (∀ c, aims c shared) ∧ (better a b shared → ahead a b shared)
~~~

现行回译　若共同生活有赖于彼此能理解，而各地生活方式都以维持共同生活为目的，也以达成此目的所需的条件为所求，那么彼此能理解是它们共有的目的。若按促进这个共同目的的程度比较，其中做得更好的在这方面就更先进。

**[Read.Velleman.exemplar](systems/parallel/Velleman.md#exemplar)**

~~~text
∀ {P : Type} (now : P → Nat) (parent other : P), now parent < now other → ¬(∀ x, now x ≤ now parent) ∧ ∀ old : P → Nat, (∀ x, old x ≤ old parent) → ¬(∀ x y, old x ≤ old y ↔ now x ≤ now y)
~~~

所读回译　只要有一人优于父母，就不能仍以父母作无可超过的标尺，也绝不可能把这种旧标尺的全部高下关系原样保留。

T04-082　一致　现有一人超过父母就排除父母居最高位。任何曾将此人排在父母之下或并列的旧标尺，都无法保留这一比较。

T11-002　一致　现有人高于父母，父母便非最高。任一旧序若以父母为最高，至少这一对的高下已变。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (surpasses : P → P → Prop) (parent other : P) (imageIsStandard independent : Prop), (imageIsStandard → ∀ x, ¬ surpasses x parent) → (∀ x, surpasses x parent → independent) → surpasses other parent → ¬ imageIsStandard ∧ independent
~~~

现行回译　若标准就是父母在心中的形象，便不会发现有人比他们更符合这一标准。孩子既能发现另有成人更符合标准，就不能把所用的标准等同于那幅形象。若这样的重新评价有赖于独立判断，孩子就已有这份能力。

**[Read.Velleman.extension](systems/parallel/Velleman.md#extension)**

~~~text
∀ {L : Type} (v : L → Option Nat) (n s l : L) (a b : Nat), v n = none → v s = some a → v l = some b → (Better v l s ↔ a < b) ∧ ¬ Better v l n ∧ ¬ Better v n l
~~~

所读回译　前项未赋值，短、长两段生活各有数值。长的较好恰在第二个数较大。它同未赋值项之间两个方向的更好都不成立。

T04-087　一致　短段得a、长段得b，长段较好当且仅当a小于b。未赋值项缺少比较所需的数值，故与长段的两个方向都不能成立。

T12-021　一致　长短生活的赋值分别是 b、a，故长的更好等价于 b 大于 a。未赋值者缺少比较必需的数值，两个方向都不成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {H : Type} (started improves reason : H → Prop) (life unborn : H), started life → improves life → ¬ started unborn → (∀ h, started h → improves h → reason h) → (∀ h, reason h → started h) → reason life ∧ ¬ reason unborn
~~~

现行回译　若把工作做完能令一生作为整体更好，因而给开了头的人一条继续活下去的理由，那么在工作已经开头的情形中有这条理由。若这条理由以开头为条件，未曾出生也就无从开头，在未曾出生的情形中便没有这条理由。

**[Read.Velleman.fission](systems/parallel/Velleman.md#fission)**

~~~text
∀ {P : Type} (follows : P → Prop) (x y : P), follows x → follows y → x ≠ y → (¬∃ z, Alone follows z) ∧ ∃ r, (∀ s, r s → follows s) ∧ Alone r x ∧ ¬r y
~~~

所读回译　两名不同继承者都满足原条件，便无唯一人选。可以另加限制只取第一人，却已把第二人排掉。

T04-063　一致　两名相异者均合原条件就排除唯一性。另取原条件的子集可使第一人唯一满足，并明确将第二人排除。

T11-046　一致　两个不同原候选排除唯一性。另选的范围包含于原范围，且以第一人为唯一人选，排除了第二人。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (follows remembers : P → Prop) (a b : P), a ≠ b → follows a → follows b → remembers a → remembers b → ¬ (∃ z, Alone follows z) ∧ ¬ (∃ z, Alone remembers z) ∧ ¬ (∃ z, Alone (fun x => follows x ∧ remembers x) z)
~~~

现行回译　若两个不同视角都接续今日的预期，也都记得这番预期，无论以接续为条件、以记得为条件，还是同时要求接续和记得，都选不出唯一的视角。

**[Read.Velleman.flight](systems/parallel/Velleman.md#flight)**

~~~text
(∃ f, OnlyIf f ∧ ¬IfBelieved f) ∧ ∀ g, OnlyIf g → IfBelieved g → g true = true ∧ g false = false
~~~

所读回译　能飞须先相信，仍容许一概飞不起来。再给相信就能飞，才得到在相信和不信两种输入上各自应验。

T06-014　一致　仅有飞行以相信为必要条件时可两种输入都不飞，补上充分条件后两个输出各等于相应输入。

T09-012　一致　只把相信当必要条件时，恒假函数可作反例。再加充分条件，相信时能飞、不信时不能飞都确定了。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S : Type} (yes no fly groundsYes groundsNo : S → Prop), (∀ s, yes s → fly s) → (∀ s, fly s → yes s) → (∀ s, no s → ¬yes s) → (∀ s, yes s → groundsYes s) → (∀ s, no s → groundsNo s) → (∀ s, yes s → fly s ∧ groundsYes s) ∧ (∀ s, no s → ¬fly s ∧ groundsNo s)
~~~

现行回译　把两种相信各自会有的后果写在相应场合里。相信会飞便飞起来。若相信不会飞就不会同时相信会飞，而飞行又以相信会飞为条件，于是他们果真不会飞。再给出彼得的话为两种相信分别提供的根据，两种情形中的信念便都既真又有可靠根据。

**[Read.Velleman.fuse](systems/parallel/Velleman.md#fuse)**

~~~text
let D := fun p (_ : Bool) => p; let R := fun p q : Bool => p && q; let N := fun (_ : Bool) x => x; D true true = R true true ∧ N true true = R true true ∧ Keeps R ∧ ¬ Keeps N ∧ ¬ Keeps D
~~~

所读回译　先有决定，后来也同意，三种办法都做。只有两项相合才做的办法通过三种指定情形的检验。只靠今天决定和只靠明天意愿的办法各有一次失败。

T02-083　一致　两项皆真时三法都做。合取法在两种单真时都不做，只看今日或明日的办法各在其中一种情况下失败。

T08-058　一致　两项皆真时三法都做。仅看决定会在真、假时失误，仅看后来的意愿会在假、真时失误。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D R : Type} (controls free voluntary : D → Prop) (provides actsFor : D → R → Prop) (d : D), (∀ x, controls x → free x → voluntary x) → (∀ x, voluntary x → ∃ r, provides x r ∧ actsFor x r) → ((controls d ∧ free d → ∃ r, provides d r ∧ actsFor d r) ∧ ((¬ ∃ r, provides d r) → ¬ (controls d ∧ free d)))
~~~

现行回译　若今天的决定既能支配明天的行动，又保有明天的自主，就必能经由明天自愿的选择生效。再依维勒曼的主张，凡这样生效的决定，都给明天的选择提供了一条起作用的理由。于是两种自主并存须有这样的理由。若原决定给不出任何理由，两者就不能兼得。

**[Read.Velleman.hearsay](systems/parallel/Velleman.md#hearsay)**

~~~text
∀ {W : Type} (p r : W → Prop), Denies (fun w => p w ∧ r w) (fun w => ¬r w) ∧ ((¬Denies p (fun w => ¬r w)) ↔ ∃ w, p w ∧ ¬r w)
~~~

所读回译　合取同报告不存在相冲突。单取 p 能避开这种冲突，当且仅当有事情如此但并无该报告的情形。

T06-043　一致　事情与报告的合取排除无报告。单独的事情与无报告不冲突，正好要求同一情形下事情成立而报告缺席。

T09-070　一致　合取含报告存在，因而与报告不存在相冲突。单取 p 不排斥无报告，恰意味着有一处 p 真而报告不存在。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (hunt report mayHunt knowsNot present : W → Prop), (∀ w, knowsNot w → ¬hunt w) → (∀ w, knowsNot w → ¬mayHunt w) → (∃ w, present w ∧ knowsNot w) → Denies (fun w => hunt w ∧ report w) (fun w => ¬report w) ∧ ¬ (∀ w, present w → hunt w) ∧ ¬ (∀ w, present w → mayHunt w)
~~~

现行回译　若断言中也含有报告已经发生这项内容，否认有过报告便同断言冲突。若同已知情形相容才可说「也许」，知道他没去打猎便排除了「他也许在打猎」。凡能同这份知识一起成立的转述，既不能一概算作对打猎的断言，也不能一概算作对其可能性的断言。

**[Read.Velleman.interrogate](systems/parallel/Velleman.md#interrogate)**

~~~text
∀ k : Int, (∀ y, years k true y + 1 = years k false y) ∧ years k true true = years k false false + 1
~~~

所读回译　无论对方供不供，自己供出对方都少一年。双方都供比双方都沉默，自己却多一年。

T05-042　一致　固定对方选择时自己供出少一年，比较双方同时改选时，双方都供反多一年。

T07-085　一致　固定对方选择，自己供出使年数少一。两人从同时沉默改为同时供出时，对方造成的两年增量扣去一年后仍多一年。

现行回译　给定各自原定的刑期，无论对方供不供，自己单独改口供出对方，都少一年。双方都供却比双方都缄口各多一年。

**[Read.Velleman.invitation](systems/parallel/Velleman.md#invitation)**

~~~text
∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ ¬ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)
~~~

所读回译　受邀后能到也能不到，原来未受邀便自然缺席这一项已不在其中。若此人最喜欢未受邀，其次赴宴，最后谢绝，每个新选项都更差。只算到场与否无法复原偏好。

T05-075　一致　邀后保留不到场的可能且可赴宴，未邀选项消失，两种新选择效用都较低，两种不到场也有别。

T07-052　一致　受邀后可赴宴或谢绝，原有的自然缺席被排除。谢绝与自然缺席都不到场却效用有别，所以到场与否不足以定效用。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (pref : Dinner → Dinner → Prop), (∀ x y z, pref x y → pref y z → pref x z) → pref .absent .attend → pref .attend .decline → after .attend ∧ after .decline ∧ ¬ after .absent ∧ (∀ d, after d → d ≠ .attend → pref .attend d) ∧ (∀ d, after d → pref .absent d)
~~~

现行回译　若原本不受邀而缺席优于出席，出席又优于谢绝，且这几项偏好可以传递，那么受邀后可以选出席或谢绝，原本的缺席已经选不到。出席优于余下的另一项，原本的缺席却优于现在每一个可选的结果。

**[Read.Velleman.leaving](systems/parallel/Velleman.md#leaving)**

~~~text
∀ strength say cost : Nat, ((Goes strength say cost true ∧ ¬Goes strength say cost false) ↔ strength < cost ∧ cost ≤ strength + say) ∧ ((∀ t, Goes strength say cost t) ↔ cost ≤ strength) ∧ ((∀ t, ¬Goes strength say cost t) ↔ strength + say < cost)
~~~

所读回译　发话才走、沉默就不走，恰好是原有动力不足而加上发话的力量便达到门槛。两种情况下都走，恰好是原动力已经足够。两种情况下都不走，恰好是合力仍不足。

T04-039　一致　仅发话时走要求原动力低于门槛而合力至少达标。原动力达标便都走，合力仍低于门槛便都不走。

T11-098　一致　发话时走且沉默时不走，对应原动力不足而合力达标。总走只看原动力达标，总不走则连合力也未达标。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S D : Type} (leaves : S → Prop) (narrated actual : S → D) (s t : S), (∀ u, leaves u) → narrated s ≠ narrated t → actual s = narrated s → actual t = narrated t → (leaves s ∧ leaves t ∧ actual s ≠ actual t) ∧ ¬ ∃ d, ∀ u, actual u = d
~~~

现行回译　若在所说的几种叙述下都将离开，写进叙述的两种不同去处又各能照说的实现，那么就有两种叙述都会使离开这句话应验，却带来不同的去处。因而这些叙述下没有一个共同固定的去处。

**[Read.Velleman.meeting](systems/parallel/Velleman.md#meeting)**

~~~text
∀ {P : Type} (a b learn : P → P → Prop), (∀ i j, Learn a learn i j ↔ Learn b learn i j) ↔ ∀ i j, ¬learn i j → (a i j ↔ b i j)
~~~

所读回译　两个起点都补上同一批关系，结果相同，恰好要求不在这批关系之内的各处原先就相同。

T06-094　一致　补入同一批关系后，批内的配对自动一致，所得关系逐对等价恰要求两起点在批外逐对等价。

T09-016　一致　补入关系取并集，补入处在两边都成立，故结果逐对相同恰取决于其余各对原先是否一致。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {C W R : Type} (localTo : C → R → Prop) (explains : R → C → W → Prop) (reason : C → W → Prop) (a b : C), (∀ c w, reason c w → LocalGround localTo explains c w) → ((∃ w, reason a w ∧ reason b w) → ∃ w, LocalGround localTo explains a w ∧ LocalGround localTo explains b w) ∧ ((¬ ∃ w, LocalGround localTo explains a w ∧ LocalGround localTo explains b w) → ¬ ∃ w, reason a w ∧ reason b w)
~~~

现行回译　若一地有理由改行某种生活方式，需要有当地人依据现有处境能理解这一改变的理由，那么两地都有理由走向同一处，须两地都能各自找到相应根据。若没有一处去向满足这个条件，便没有双方都有理由采取的共同去向。

**[Read.Velleman.mirror](systems/parallel/Velleman.md#mirror)**

~~~text
(∃ x y : Bool, (x = y ∧ y = x) ∧ x = true) ∧ (∃ x y : Bool, (x = y ∧ y = x) ∧ x = false) ∧ ∀ a b, ∃ z, Meets a b z ∧ ∀ u, Meets a b u → u = z
~~~

所读回译　两人都且仅在对方做时才做，既可都做也可都不做。另把两人是否已作相应承诺给定，若各人行动恰随对方有无该承诺，行动组合就唯一。

T03-002　一致　两个布尔值相等时可同真、同假。给定承诺 a、b 后，Meets 把行动对唯一规定为 (b,a)。

T09-073　一致　行动互随的等式既有双真解也有双假解。给定双方承诺后，行动对的两坐标都由对方承诺指定，故存在且唯一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (a g : Prop) (t u : Nat), (a → g ∧ u < t) → (g → a ∧ t < u) → ¬ a ∧ ¬ g
~~~

现行回译　若阿方斯只有在加斯东已经先动手的情形才动手，加斯东也只有在阿方斯已经先动手的情形才动手，则两人谁都动不了手。

**[Read.Velleman.nurse](systems/parallel/Velleman.md#nurse)**

~~~text
∀ {D : Type} (go : D → D) (say : D → Prop) (s l : D), s ≠ l → (∀ x, go x = x) → (∀ x, say x ↔ x = s) → (go s = s ∧ go l = l) ∧ ¬say l ∧ ¬(∃ x, go x = s ∧ go x = l) ∧ ¬(∃ y, ∀ x, go x = y)
~~~

所读回译　设手术室和化验室不同，护士总按预告去相应地点，医生实际只说手术室。说手术室就去手术室，说化验室就去化验室，尽管后者没有说出。同一答话不能让去处既是手术室又是化验室，也没有对所有答话固定不变的去处。

T05-053　一致　预告与去处逐项相同，实际只说了手术室。两地点有别同时排除一答两去与所有答话同去。

T12-034　一致　答话与去处逐项对应，实际仅说手术室。两室有别，同时排除一句兼指两个去处和所有答话同去一处。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (go : D → D) (reasonable say : D → Prop) (s l : D), s ≠ l → reasonable s → reasonable l → (∀ d, reasonable d → go d = d) → (∀ d, say d ↔ d = s) → (∀ d, say d → go d = d) ∧ say s ∧ ¬say l ∧ go l = l ∧ go s ≠ go l
~~~

现行回译　在先行条件使医生只会说手术室的情形下，他实际所说的符合护士随后所做的。化验室也在护士愿意照办的范围内。医生不会这样说，但假若说了，护士的去向就会符合这句预告，同她实际要去的地方有别。

**[Read.Velleman.odds](systems/parallel/Velleman.md#odds)**

~~~text
∀ g d w l : Nat, 0 < d → 0 < l → (w*g = l*d ↔ w*(g+d) = (w+l)*d) ∧ (w*g = l*d → w*g < (w+l)*d)
~~~

所读回译　损失和负方权重为正。两面加权损益相等恰在胜方权重乘收益损失之和等于总权重乘损失时。此时胜方权重乘收益却严格小于总权重乘损失。

T06-091　一致　正的损失和负方权重下，平衡式两边同加胜方权重乘损失即得第二式，原加权收益严格低于总权重乘损失。

T11-025　一致　等式两边同加胜方权重乘损失即得改写式。相等时胜方权重也为正，故总权重乘损失严格更大。

现行回译　假定损失和负方权重都大于零。加权收益同加权损失相等，等价于胜方权重乘以损益之和等于总权重乘损失。此时胜方权重若只乘收益，结果严格偏小。

**[Read.Velleman.partnership](systems/parallel/Velleman.md#partnership)**

~~~text
∀ {P V : Type} (dignity : P → V) (history : P → Prop) (w s : P), dignity w = dignity s → history w → ¬history s → (¬∃ f : V → Prop, ∀ p, history p ↔ f (dignity p)) ∧ ∃ g : V → Prop → Prop, g (dignity w) (history w) ∧ ¬g (dignity s) (history s)
~~~

所读回译　两人在人格价值这一标记上相同。只读它找不出谁与当事人有特定关系。把共同经历也给出便能分开。

T05-022　一致　“谁与当事人有特定关系”预设两人经历有别，价值相同使单看价值无法区分，加上经历便可分开。

T07-057　一致　两人价值相同而特定经历一有一无，故价值不能决定这一关系。加入经历后，判据可在这两人身上给出不同结果。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (commit rely : P → P → Prop) (worthier : P → P → Prop) (ground : P → P → P → Prop) (h w s : P), ¬ worthier w s → (commit h w ∧ commit w h) → (rely h w ∧ rely w h) → (∀ x, commit h x → commit x h → rely h x → rely x h → ground h x s) → ¬ worthier w s ∧ ground h w s
~~~

现行回译　妻子并不比另一位遇险者更值得活下来。若彼此的承诺和依赖足以给出优先救助伴侣的理由，那么夫妻间既有这些承诺与依赖，丈夫也就有这段关系给他的理由先救妻子。

**[Read.Velleman.pulled](systems/parallel/Velleman.md#pulled)**

~~~text
∀ a b : Nat, 0 < a → a < b → (∀ x, x ≤ a → Limited a x = x) ∧ Limited a b = a ∧ ¬ (∃ n d : Nat, 0 < d ∧ ∀ x, d * Limited a x = n*x)
~~~

所读回译　给定正的力度上限和高于上限的一次出力。不超过上限的任一力度都维持原值，这次超限出力则收在界上。无法将所有力度一律乘以同一个非负有理数就得到这些反应。

T02-091　一致　界内原样保留，超限的 b 截为 a。正分母与自然数分子表示非负有理数，末项排除统一比例。

T11-033　一致　取最小值使界内原样保留、超限时取上限。正分母与自然数分子恰好表示所排除的统一非负有理倍率。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (supervises restrains noticed interrupts : Prop), (supervises → restrains ∨ (noticed ∧ interrupts)) → (supervises → ¬ interrupts → restrains) ∧ (supervises → ¬ restrains → noticed ∧ interrupts) ∧ (¬ restrains → ¬ interrupts → ¬ supervises)
~~~

现行回译　若敬重起监督作用时，或能使人收住，或会重回心头并打断对练，那么对练没有中断而监督仍起作用时，出拳便有所收敛。若已经收不住而监督仍起作用，敬重就得重回心头并打断对练。两样都没发生，便是监督失灵。

**[Read.Velleman.pump](systems/parallel/Velleman.md#pump)**

~~~text
∀ w a b c d : Nat, 0 < d → Trade w d a → Trade a d b → Trade b d c → c + 3*d = w ∧ c < w ∧ (¬∃ u : Prize → Nat, ∀ p q, Beats p q → u q < u p) ∧ ∃ r : Prize → Prize → Nat, ∀ p q, Beats p q → r q p < r p q
~~~

所读回译　三次交易确实完成、每次收同一正费用，最后钱少三份。循环次序无法给三个对象各配一数来表示。若容许按所放弃者另定数值，三组比较却能一起表示。

T01-094　一致　三次等额正收费使余额严格减少三份。循环胜负不容单项严格排序，按有序对象对赋值却可同时满足三次比较。

T11-090　一致　三次交易各扣 d，余额少 3d。循环严格次序排除单个对象赋值，按比较双方赋值则可满足三对不等式。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (w a b c x y z : Nat) (first second third : Prize × Prize), 0 < x → 0 < y → 0 < z → Trade w x a .g .h first → Trade a y b .f .g second → Trade b z c .h .f third → c + x + y + z = w ∧ c < w ∧ third ≠ forgoing .h .g ∧ (∀ d t fourth, 0 < t → Trade c t d .g .h fourth → fourth = first ∧ d + y + z + t = a ∧ d < a)
~~~

现行回译　只要三回都肯付钱成交，末了就比起初少了三笔费用。手中虽又有 H，若所得物还要连同放弃的东西一起记，终点和起点便有别。若再舍 H 换回 G 并付费，才重回第一次成交后舍 H 得 G 的处境，手里的钱却比那时少了。

**[Read.Velleman.reception](systems/parallel/Velleman.md#reception)**

~~~text
∀ {p q : Prop}, p → q → ∀ heardP heardQ : Prop, triggered p q heardP heardQ ↔ heardP ∧ heardQ
~~~

所读回译　在两句都说妥的条件下，按此互认办法，两头都被激活还须且只须各自领会对方。

T02-060　一致　提议与答复都已说出，展开双方的激活条件后，恰好还要提议者听见答复、答复者听见提议。

T10-047　一致　说出要约和答复已由前提给定，双方各自激活所余的条件就是各听到对方，二者缺一不可也共同充分。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {U : Type} (issued understood credited recognized : U → Prop) (u v : U), (∀ x, issued x → understood x ∧ credited x) → (∀ x, issued x → understood x → credited x → recognized x) → ((issued u ∧ issued v) ↔ (issued u ∧ issued v ∧ recognized v ∧ recognized u))
~~~

现行回译　若双方每次听到对方表明意向，都会听懂并相信，听懂而相信便能认出对方已立意，那么双方各自表明意向，就等于双方表明意向而且彼此认出对方已立意。

**[Read.Velleman.reinforcement](systems/parallel/Velleman.md#reinforcement)**

~~~text
∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r ≤ k
~~~

所读回译　强度相加且用自然数记，弱的一边所获增援有一个刚好足以反超的最小值。

T05-085　一致　给出的增援量自身使弱方反超，且任一增援能反超恰在不小于此量时，正是最小门槛。

T07-016　一致　对原来较弱的 a，增援 r 后严格超过 b，且所有成功增援恰是大于等于 r 的自然数。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {M : Type} (best : M → Prop) (backs : M → M → Prop) (wins : (M → Prop) → Prop) (m d : M), best m → (∀ x, best x → backs d x) → ¬ wins (fun x => x = m) → (backs d m → wins (Backed m d)) → d ≠ m ∧ backs d m ∧ ∃ g, wins g ∧ g m ∧ g d
~~~

现行回译　若在所举场合，依理由行事的愿望支持了给出最好理由的动机，这项动机单独不能取胜，得到该愿望的支持后两者合力便能取胜，那么提供支持的是另一个动机，获胜的组合中既有原来的弱动机，又有支持它的动机。

**[Read.Velleman.reported](systems/parallel/Velleman.md#reported)**

~~~text
(∀ d, record d .source .primary ∧ record d .teller .evidential ∧ ¬record d .teller .primary) ∧ record False .teller .dependent ∧ ¬record True .teller .dependent ∧ ¬∃ f : Prop → Prop, ∀ d, record d .teller .dependent ↔ f (record d .source .primary)
~~~

所读回译　转述者无论是否当即表示异议，第三方对消息内容负原始责任，转述者对证据负责，不负原始责任。转述者未表示异议就有从属承诺，表示异议就没有。只看第三方是否负原始责任，决定不了转述者的从属承诺。

T04-002　一致　不论有无异议，原始责任在第三方，转述者对证据负责。异议只改变后者的从属承诺，故只看前者原始责任无法判定。

T11-088　一致　来源的原始责任不随异议变化，转述者始终负证据责任。其从属承诺随异议改变，不能只由前者决定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (principal animator : P) (committed : P → Prop) (introduces : P → P → Prop) (dissent dependent : P → Prop), principal ≠ animator → committed principal → introduces animator principal → (∀ p a, p ≠ a → committed p → introduces a p → ¬ dissent a → dependent a) → committed principal ∧ (¬ dissent animator → dependent animator) ∧ (¬ dependent animator → dissent animator)
~~~

现行回译　第三方为消息担保，转述者把这份承诺带进谈话。依照法勒所说的协作原则，若转述者没有立即表示异议，就负有从属承诺。反过来，若他没有这项从属承诺，便须已立即表示异议。

**[Read.Velleman.retrospect](systems/parallel/Velleman.md#retrospect)**

~~~text
∀ {D P : Type} (child : D → P) (regret : D → Prop) (a b : D), child a = child b → regret a → ¬regret b → a ≠ b ∧ ¬∃ f : P → Prop, ∀ d, regret d ↔ f (child d)
~~~

所读回译　若两种呈现方式指向同一个孩子，母亲在前一种方式下后悔，在后一种方式下并不后悔，两种呈现方式必有别。后悔与否不能只由所指的孩子决定。

T05-060　一致　同指一个孩子而后悔取值相反，既迫使呈现方式相异，也排除仅从孩子恢复后悔的谓词。

T09-062　一致　同指一个孩子的两种呈现下，后悔一真一假，既排除呈现同一，也排除任何只取孩子为输入的后悔判准。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D P : Type} (child : D → P) (regret glad : D → Prop) (a b : D) (metThen reasonFromMeeting : Prop), child a = child b → regret a → glad b → ¬ regret b → (reasonFromMeeting → metThen) → ¬ metThen → (child a = child b ∧ a ≠ b ∧ regret a ∧ glad b) ∧ ¬ reasonFromMeeting
~~~

现行回译　若两种呈现指向同一孩子，母亲后悔在十四岁生下孩子，却庆幸有相识中的孩子，又不后悔有他，那么后悔与庆幸分别落在不同的呈现上。若以相识为根据的理由须先有相识，生育前这份根据还不能用来作决定。

**[Read.Velleman.sameToss](systems/parallel/Velleman.md#sametoss)**

~~~text
(∀ s, (∃ r, coupon s r < 2) ∧ ∃ r, 2 < coupon s r) ∧ (∀ r, coupon true r + coupon false r = 5 ∧ 2+2 < coupon true r + coupon false r) ∧ ¬ (∀ x y, 2+2 < coupon true x + coupon false y)
~~~

所读回译　以五十万美元为单位。两张票单独各有低于二和高于二的结果。押同一次掷币的相反两面，合计总是五，超过两份确定的二。结果若能独立指定便无此保证。

T02-094　一致　每张票可得零或五，同次相反押法必有一张得五，总额超过四。分开指定结果时则可两张都得零。

T08-068　一致　两张票各自都有零和五两种值。共用一次结果时恰一张得五，分开指定则可令两张都为零。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
(∀ s, (∃ r, coupon s r = 0) ∧ (∃ r, coupon s r = 5)) ∧ (∀ r, coupon true r + coupon false r = 5 ∧ 2 < coupon true r + coupon false r)
~~~

现行回译　以五十万美元为一份。单拿任何一张赌票，都可能一无所得，也可能得五份。两张同拿，合计必得五份，稳稳超过单次可得的两份。

**[Read.Velleman.search](systems/parallel/Velleman.md#search)**

~~~text
∃ seek : Bool → Bool → Prop, (∀ x, ∃ y, seek x y) ∧ ¬ ∃ y, ∀ x, seek x y
~~~

所读回译　可让两次寻找各有对象，又没有同一个对象两次都寻找。

T05-087　一致　每次可各取一个寻找对象，但不存在对两次寻找都适用的同一个对象，量词顺序准确。

T07-034　一致　每次寻找都可另择对象，否定项只排除某个固定对象同时是两次寻找的目标。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P X M : Type} (seek : P → X → Prop) (locate : X → M), (∀ has, LocalSearch seek locate has → SharedMotive seek has) ↔ ∃ m, ∀ p x, seek p x → ∃ y, seek p y ∧ locate y = m
~~~

现行回译　若仅靠局部要求就能保证所有寻找者都有某一个动机，恰须有一个动机，每位寻找者所找的东西中至少有一件对应这个动机。反过来，若有这样的动机，局部要求就保证每位寻找者都有它。

**[Read.Velleman.stepOut](systems/parallel/Velleman.md#stepout)**

~~~text
∀ {R : Type} (all base : R → Prop) (supports : (R → Prop) → Prop), (∀ r, base r → all r) → supports base → ¬supports all → (∃ r, all r ∧ ¬base r) ∧ ¬ (∀ x y, (∀ r, x r → y r) → supports x → supports y)
~~~

所读回译　基本身份给的理由都列在当下理由里。若只看前者支持退出，看全体却不支持，全体里必有前者之外的理由，添理由一概不改变原有支持的规则不成立。

T01-032　一致　基本理由包含于全体，支持退出的判断却丢失，故必有新增理由，这次扩充本身已反驳支持的单调性。

T09-089　一致　基本理由全在当下理由中，原有的支持却消失了，故必有新增理由。这两个理由集也直接反驳增添理由总能保留支持。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {R : Type} (current base : R → Prop) (supports : (R → Prop) → Prop), (∀ r, base r → current r) → supports base → ¬supports current → (∃ r, heldBack current base r) ∧ supports (fun r => current r ∧ ¬heldBack current base r)
~~~

现行回译　作为理性的人所有的理由也在当下的理由之内。若只凭这些理由权衡，足以支持退出，而原有的理由合在一起却不支持，那么暂且搁置的理由中至少有一条确是自己现在所有的。把这些理由一并搁置后，余下的理由支持退出。

**[Read.Velleman.sufficient](systems/parallel/Velleman.md#sufficient)**

~~~text
∀ g l : Nat, 0 < g → ∀ n : Nat, ∃ w, n < w ∧ l < w*g ∧ w < w+1
~~~

所读回译　只要胜出的额外效用为正，用同一整数刻度记有限损益，给定任一界都能找到比它多的胜签，再放一张负签。期望净收益已正，风险仍未消失。

T05-034　一致　任给上界可再增胜签，使胜签总收益超过一张负签的损失，而胜签数仍严格小于总签数。

T08-095　一致　胜签数 w 能超过任意界，胜签总增益超过一张负签的损失，而 w 小于总签数 w+1，仍有抽中负签的可能。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (preferSure : Nat → Prop), (∀ w, 0 < w → preferSure w) → ¬ ∃ gain loss : Nat, 0 < gain ∧ ∀ w, 0 < w → (preferSure w ↔ w*gain < loss)
~~~

现行回译　取一张负签、若干胜签，数目记作 w。若每次都严格偏好确定款，就没有一对有限的整数效用差，既使赢时的增益为正，又能把每次偏好表示成输时的损失大于 w 倍的增益。

**[Read.Velleman.thirdParty](systems/parallel/Velleman.md#thirdparty)**

~~~text
∀ {P : Type} (d t s : P) (alive responds : P → Prop), ¬ alive d → (∀ x, responds x → alive x) → t ≠ s → responds t → ¬ responds d ∧ ∃ y, y ≠ d ∧ y ≠ s ∧ alive y ∧ responds y
~~~

所读回译　若只有活着的人能表达这种反应，另有一位有此反应且有别于幸存者的人，那么受害人既已死亡便不能作此反应，另有一个与两者都不同的活人能。

T06-051　一致　反应以活着为必要条件，死者不能反应。已给出的反应者既与幸存者有别，也必因活着而有别于死者。

T08-012　一致　死者不能反应，已知有反应的那位必活着，故既异于死者，又按前提异于幸存者。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (alive canResent grounds : P → Prop) (dead survivor : P) (anxietyRational : Prop), ¬ alive dead → (∀ x, canResent x → alive x) → (∃ x, x ≠ survivor ∧ canResent x) → (∀ x, canResent x → grounds x → anxietyRational) → ¬ canResent dead ∧ ∃ x, x ≠ dead ∧ x ≠ survivor ∧ canResent x ∧ (grounds x → anxietyRational)
~~~

现行回译　若死者已无法作出反应，有旁人可能替他抱不平，那么能够作这种反应的就另有其人。若这位旁人有理由这样反应，而这样的根据能使幸存者的担心成为合理，则幸存者有理由担心自己招致这样的怨恨。

**[Read.Velleman.tickets](systems/parallel/Velleman.md#tickets)**

~~~text
1*(7-3 : Nat) = 2*(3-1 : Nat) ∧ 1*7 + 2*1 = (1+2 : Nat)*3 ∧ 1*(7-3 : Nat) ≠ (1+2 : Nat)*(3-1) ∧ 1*7 + 1*1 ≠ (1+1 : Nat)*3
~~~

所读回译　胜负一比二，收益四和损失二正好抵消，赌局与确定的三同值。胜率却不等于二除四，胜负各半时赌局也不与三同值。

T02-018　一致　前两式核对一比二的盈亏抵消与加权均值，后两式分别排除胜率为二分之一和等权均值为三。

T08-076　一致　一胜两负使加权得失抵消，对应均值三。第三式比较的是 1/3 与 2/4，末式排除等权时均值仍为三。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ a b c w l : Nat, c < b → b < a → 0 < l → (w*a + l*c = (w+l)*b ↔ w*(a-b) = l*(b-c)) ∧ (w*a + l*c = (w+l)*b → w*(a-b) < (w+l)*(b-c))
~~~

现行回译　甲、乙、丙的效用依次递减，负方权重为正。赌局均值等于乙，当且仅当胜方权重乘赢时多得的效用等于负方权重乘输时少得的效用。若把后一项的负方权重换成总权重，等式右边就过大。

**[Read.Velleman.walks](systems/parallel/Velleman.md#walks)**

~~~text
separate true true = conditional true true ∧ Mutual conditional ∧ ¬ Mutual separate ∧ ¬∃ p : Result → Prop, ∀ f, Mutual f ↔ p (f true true)
~~~

所读回译　双方的话都有效时全都出门。抽走对方的那句话，自己是否仍出门在两种安排下不同。仅看完整情形的结果不能判定这种相依性。

T04-028　一致　两种安排在双方都发话时均为两人出门，撤去一方发话后另一人只在相依安排下停步，故完整结果不足以区分。

T07-072　一致　完整情形两种安排都让双方出门。单撤一方的话，另一方只在条件式安排中停止出门，故完整结果不能决定相依性。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {U A : Type} (says : U → Prop → Prop) (prompt : U → U → A → Prop) (u v : U) (a b : A) (p q : Prop), says u p → says v q → says u (q → prompt u v a) → says v (p → prompt u v b) → (PairSays says u v (prompt u v a) → prompt u v a) → (PairSays says v u (prompt u v b) → prompt u v b) → (PairSays says u v (prompt u v a) ∧ PairSays says v u (prompt u v b)) ∧ (prompt u v a ∧ prompt u v b)
~~~

现行回译　若各自都表明自己的意向，且都说出在对方有相应意向时两句话将合力催自己出门，那么对双方各有一条由这两句话推出的结论，说明这番话会催自己动身。若双方各自都因不愿让所说落空而照此行动，就同有这一番话在促成各自的散步。

**[Read.Weatherson.actualToss](systems/parallel/Weatherson.md#actualtoss)**

~~~text
∀ n, (∀ k, stillOpen 2 2 = 3 ∧ stillOpen (k+2) 2 < 2^(k+2)) ∧ (stillOpen n 2 = 2^n ↔ n ≤ 1)
~~~

所读回译　两投后只余三种可继续的前缀。每个至少两投的长度都有停下的情形，所有前缀都能继续仅在长度为零或一时成立。

T04-052　一致　两投时可继续数为三，从两投起始终少于全部前缀数。零投及一投分别有一和两个可继续前缀，正好全数可继续。

T12-087　一致　两投的四种前缀有三种继续。长度至少二时可继续数严格小于全部前缀数，零投或一投则恰好全部继续。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (toss head : Nat → Prop), (∀ (i j : Nat), i < j → toss i → head i → toss j → head j → ∀ (k : Nat), j < k → ¬toss k) → toss 1 ∧ head 1 → toss 2 ∧ head 2 → (∃ (j : Nat), 1 < j ∧ toss j ∧ head j) ∧ ¬∃ (j : Nat), 2 < j ∧ toss j ∧ head j
~~~

现行回译　若第一投和第二投都是正面，就确有一次在第一投以后的正面，却没有任何一次实际掷出的正面在第二投以后。

**[Read.Weatherson.avoidDominance](systems/parallel/Weatherson.md#avoiddominance)**

~~~text
∀ n x y : Int, (∀ i, SquareLoss (3*n) x y i ≤ SquareLoss (3*n) n n i) → ¬∃ j, SquareLoss (3*n) x y j < SquareLoss (3*n) n n j
~~~

所读回译　若另一对预测的损失在三点都不高于原预测，就没有一点更低。

T04-006　一致　以原预测（n，n）为基准，三个可能点都比较平方损失。处处不高于基准这一前提排除了任一点严格更低。

T11-041　一致　三点对应无标记与两种布尔标记，基准预测为同取 n。逐点损失不增就排除任何一点严格下降。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (yes₁ no₁ yes₂ no₂ : T → Int) (third : T), (∀ (t : T), yes₁ third + 2 * no₁ third ≤ yes₁ t + 2 * no₁ t) → (∀ (t : T), yes₂ third + 2 * no₂ third ≤ yes₂ t + 2 * no₂ t) → ∀ (a b : T), no₁ a + no₂ b ≤ no₁ third + no₂ third → yes₁ a + no₂ b ≤ yes₁ third + no₂ third → no₁ a + yes₂ b ≤ no₁ third + yes₂ third → ¬(no₁ a + no₂ b < no₁ third + no₂ third ∨ yes₁ a + no₂ b < yes₁ third + no₂ third ∨ no₁ a + yes₂ b < no₁ third + yes₂ third)
~~~

现行回译　若另一对报告在三点的损失各自都不高于两句各报三分之一的损失，就没有一点能严格降低。

**[Read.Weatherson.bentham](systems/parallel/Weatherson.md#bentham)**

~~~text
∀ n : Nat, 3*partialBentham (n+1) < 2*(4^(n+1)-2^(n+1))
~~~

所读回译　任一非空有限前段的条件期望严格低于三分之二。

T03-025　一致　令 m=n+1，则 4ᵐ−2ᵐ 为正。用前段放大后的和除以它，原不等式恰给出该比值严格小于三分之二。

T09-027　一致　记正的前段长为 k。分母 4^k－2^k 为正，故条件期望小于三分之二恰等价于分子三倍小于分母两倍。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (n : Nat), 0 < partialMass (n + 1) ∧ 3 * partialBentham (n + 1) < 2 * partialMass (n + 1)
~~~

现行回译　每个非空有限前段的概率和都严格为正，收益加权和的三倍严格小于概率和的两倍，故条件均值低于三分之二。

**[Read.Weatherson.bestThreshold](systems/parallel/Weatherson.md#bestthreshold)**

~~~text
∀ n x a : Int, 0 ≤ x → x < n → numerator n x a ≤ numerator n x x ∧ (numerator n x a = numerator n x x ↔ a = x)
~~~

所读回译　在给定分段式下，选 x 的条件期望最大，也只有选 x 能取到这个值。x 取零就是事前选择。

T04-055　有差异　公式限定0≤x\<n，中文只提分段式。取x=n=1时，选零和选一都得零，选一便不再是唯一的最优行动。

T12-084　有差异　唯一最优要求 0≤x\<n，中文未写该限制。取 n=x=1 时，选零与选一在给定分段式中都得到零。

现行回译　任取整数 n、x、a，0 ≤ x \< n。分子按 a \< x 时取 a(n−x)，其余取 a(n−a)−n(a−x)。行动 a 所得分子至多等于选 x 时的分子，且两者相等当且仅当 a = x。

**[Read.Weatherson.coinBet](systems/parallel/Weatherson.md#coinbet)**

~~~text
∀ j : Nat, tailReturn 0 j = 1 ∧ 2 * paid j (j+1) ≠ 2^j
~~~

所读回译　事前每项固定赌注的期望是一。要使期望为二分之一，胜时奖金的两倍应当等于 2ʲ，给定奖金不满足这条等式。

T05-096　一致　对每个 j，事前值固定为一，胜时实付为 2 的 j 次方，其两倍确实不等于中文列出的 2 的 j 次方。

T07-020　一致　事前回报取一与 2ʲ 的较小值，恒为一。胜时奖金为 2ʲ，两倍不等于 2ʲ，正是回译中半数条件未满足。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (j : Nat), (∀ (f : Nat), paid j f = 2 ^ j ↔ j < f) ∧ expectedBet 0 j 1 ∧ 2 * paid j (j + 1) ≠ 2 ^ j
~~~

现行回译　支付 2ʲ 恰在 F＞j 时。以胜率 2⁻ʲ 算，事前期望为一。若期望为印本的二分之一，胜时奖金的两倍须等于 2ʲ，实给奖金不符。

**[Read.Weatherson.coinRule](systems/parallel/Weatherson.md#coinrule)**

~~~text
∀ k : Nat, (∀ j, tailReturn k j ≤ tailReturn k (k+1)) ∧ paid (k+1) (k+1) = 0
~~~

所读回译　选择第 k 加一号赌注时，没有别的赌注有更高条件收益，在实际停掷点的收入却是零。

T02-043　一致　固定 k 后，每项条件收益都不高于第 k＋1 项，容许并列。该项与停掷点同号时实得为零。

T12-063　有差异　公式在停掷点也为 k+1 时才给出零收入的断言。中文未限定实际停掷点等于赌注编号，若停在 k+2 就有收入。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (k : Nat), expectedBet k (k + 1) (2 ^ k) ∧ (∀ (j r : Nat), expectedBet k j r → r ≤ 2 ^ k) ∧ paid (k + 1) (k + 1) = 0
~~~

现行回译　第 k＋1 号赌注的条件期望是 2ᵏ。任一赌注的条件期望均不超过它。若实际 F＝k＋1，所选赌注却正好付零。

**[Read.Weatherson.conditionalBet](systems/parallel/Weatherson.md#conditionalbet)**

~~~text
∀ k j : Nat, tailReturn k j * (2^(max k j)) = (2^k)*(2^j)
~~~

所读回译　条件收益取 2ᵏ 与 2ʲ 中较小的一个，乘以 2 的 max(k,j) 次幂，得到 2ᵏ 与 2ʲ 的积。

T03-024　一致　条件收益取两幂中较小者，指数取 max(k,j) 得较大者。二者相乘正是原来两个幂的积。

T12-083　一致　条件收益按定义取两个幂的较小值，较大指数对应较大的幂，二者相乘就恢复原来两项的积。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (k j : Nat), (∀ (f : Nat), k + 1 ≤ f ∧ j < f ↔ max k j < f) ∧ ∀ (r : Nat), expectedBet k j r ↔ r = min (2 ^ k) (2 ^ j)
~~~

现行回译　同时得到这项信息又赢钱，恰在 F＞max(k,j) 时。给定该信息的期望 r 满足 r·2^max(k,j)＝2ᵏ·2ʲ，解恰为 2ᵏ 与 2ʲ 中较小者。

**[Read.Weatherson.domain](systems/parallel/Weatherson.md#domain)**

~~~text
∃ f g : Bool → Option Bool, f ≠ g ∧ (∃ x, f x = some true ∧ g x = some true) ∧ ¬ Varies f g ∧ Varies f (fun _ => some false)
~~~

所读回译　有两个不同的部分函数，在一个输入同真，在所有共同有定义的输入都不分歧。把第二个换成恒假函数就会有分歧。

T01-009　一致　两函数可以在定义域上不同，共同有值处却全相同。原来同真的输入使第一函数与恒假函数分歧。

T09-045　一致　分歧要求同一输入上两边都有值且值不同。两部分函数虽异却无此分歧，已有同真处足以使第一项与恒假函数分歧。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X Y : Type} (f g : X → Option Y) (truth : Y), (∀ (x : X) (y : Y), f x = some y → y = truth) → (∀ (x : X) (y : Y), g x = some y → y = truth) → (∃ (x : X), f x = some truth ∧ g x = none) → f ≠ g ∧ ¬Varies f g
~~~

现行回译　这两个部分函数不同，却没有任何同一输入能让二者都给出结果而结果相异。

**[Read.Weatherson.exchangeLoss](systems/parallel/Weatherson.md#exchangeloss)**

~~~text
let p : Int → Prop := fun v => -1 ≤ v ∧ v ≤ 6; (∀ i, ∃ v, p v ∧ trade i v) ∧ ¬ Permits p trade
~~~

所读回译　若差值可在负一到六之间取整数，两笔各能找到许可值，合在一起却没有共同的支持集。

T06-009　一致　区间含负一和六。两笔分别需值至少五、至多零，故可各取许可值，却无非空集合能同时支持两笔。

T09-051　一致　区间内分别能取至多零和至少五的整数。共同支持集须非空且每个值都通过两笔交易，故无法取得。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P V : Type} (allowed : P → Prop) (le : V → V → Prop) (phi psi plusFive : P → V), (∀ (a b c : V), le a b → le b c → le a c) → (∀ (p : P), allowed p → ¬le (plusFive p) (psi p)) → (∃ (p : P), allowed p ∧ le (plusFive p) (phi p)) → (∃ (p : P), allowed p ∧ le (phi p) (psi p)) → (∀ (i : Swap), ∃ (p : P), allowed p ∧ trade le phi psi plusFive i p) ∧ ¬Permits allowed (trade le phi psi plusFive)
~~~

现行回译　若两笔交易各有许可的估计支持，期望效用的弱比较可传递，而且每一许可估计都将 ψ 加五元看得比 ψ 好，那么两笔单取都可行，合起来得不到共同支持。

**[Read.Weatherson.exposure](systems/parallel/Weatherson.md#exposure)**

~~~text
∀ u d g : Nat, 0 < d → 0 < u*g → Prefers u d g 0 ∧ ∃ b, (∀ l, b ≤ l → ¬ Prefers u d g l) ∧ ∀ l, l < b → Prefers u d g l
~~~

所读回译　失败有正权重，加权收益也为正，零损失时严格有利，且存在首个临界值。从该值起不再严格有利，所有较小损失都严格有利。

T06-080　一致　零损失时严格有利。存在同一个临界值，所有小于它的损失均有利，等于或超过它时均不再严格有利。

T09-063　一致　正的加权收益使零损失时严格有利。临界值以下全部有利，从临界值本身起全部失去严格优势，界点归属一致。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (yes no actP actNotP otherP otherNotP : Int) (start permitted : Prop), otherP < actP → yes * (actP - otherP) < no * (otherNotP - actNotP) → (start → otherP < actP → permitted) → (permitted → weightedPayoff yes no otherP otherNotP ≤ weightedPayoff yes no actP actNotP) → weightedPayoff yes no actP actNotP < weightedPayoff yes no otherP otherNotP ∧ ¬start
~~~

现行回译　若在 p 下多得的效用乘相应权重，严格小于在非 p 下少得的效用乘相应权重，那么第一方案的期望效用严格较低。依上述两项许可条件，p 就不能用作这次选择的起点。

**[Read.Weatherson.fiction](systems/parallel/Weatherson.md#fiction)**

~~~text
∀ {X : Type} (D G V : X → Prop), (∀ x, V x → G x) → (∀ x, D x → ¬ G x) → (∃ x, D x) → (∃ x, D x ∧ ¬ V x) ∧ ¬ Supports D V
~~~

所读回译　若有符合细节的实现，且每个实现都排除判语所需的条件，则有满足细节而不具判语的实现，且没有兼具两者的实现。

T06-001　一致　“判语所需”表示凡具判语者必具该条件。细节排除此条件且有实例，故有反例又无兼具细节与判语的实现。

T12-038　一致　判语以 G 为必要条件，符合细节却排除 G。细节有实例就给出反例，兼具细节和判语的实例则一个也没有。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W R : Type} (openDetail : W → Prop) (looks : W → R) (grounds : W → R → Prop), (∀ (w : W), openDetail w → grounds w (looks w)) → (∃ (u : W), ∃ (v : W), openDetail u ∧ openDetail v ∧ looks u ≠ looks v) → (∀ (w : W), openDetail w → ∃ (r : R), looks w = r ∧ grounds w r) ∧ ¬∃ (r : R), ∀ (w : W), openDetail w → looks w = r ∧ grounds w r
~~~

现行回译　若每次补足外观都给出相应根据，而且故事容许两种不同的样子，那么每次都有某个具体样子充当根据，却没有一种具体样子在一切补写中都如此。

**[Read.Weatherson.hamburger](systems/parallel/Weatherson.md#hamburger)**

~~~text
∃ f g : Bool → Bool, f false = true ∧ f false = g false ∧ Sensitive f ∧ ¬ Sensitive g ∧ ¬ ∃ r : Bool → Prop, ∀ h, Sensitive h ↔ r (h false)
~~~

所读回译　有两人在无知时都会吃，一人在知道后改变，一人不改。只凭无知时的反应，不存在能恰好识别这种差别的准则。

T02-056　一致　无知时两人都吃，知情后仅一人改变。同一个无知反应对应两种敏感性，故不存在只据此判定的规则。

T07-092　一致　两人无知时都吃，知情后只有一人改变。因而把无知时的同一反应交给任何固定判据，都不能判出是否改变。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (wrong unaware eats wouldEat motive makesDifference excuses : Prop), wrong ∧ unaware ∧ eats → wouldEat → ¬motive → ¬makesDifference → (wrong → unaware → eats → excuses → makesDifference) → (unaware ∧ eats) ∧ ¬(¬wouldEat ∨ motive) ∧ ¬excuses
~~~

现行回译　知道有错便不这样做，或把错误判断当作行动理由，两种联系在这一例中都找不到。若免责要求无知确曾影响行动，原例的无知便不能免责。

**[Read.Weatherson.jelly](systems/parallel/Weatherson.md#jelly)**

~~~text
∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b < m+m)
~~~

所读回译　三点权重严格递减，另一份次序颠倒，两端各是其中一份的独峰。两份等权相加后，中点独占最高，恰在两端之和小于中值两倍时。

T06-040　一致　逆序的两份权重分别在两端独峰，相加后两端同为 a 加 b，中点为两倍 m，独峰须严格超过两端。

T12-008　一致　两份分布的最大项分别在低端和高端。合并后两端均为 a+b，中点要独高须且只须两倍 m 超过它。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (c : Int), (centered c ↔ c = 391) ∧ (∀ (d : Int), (d - 5) * (d - 5) = d * d + 25 - 10 * d ∧ (d + 5) * (d + 5) = d * d + 25 + 10 * d) ∧ (∀ (d : Int), d ≠ 0 → d * d < 4 * (d * d)) ∧ ∀ (n : Nat), 2 ^ n * factorial n ≤ factorial (2 * n)
~~~

现行回译　平方和的中心恰为 391。两项平方分别是 d²＋25 减去和加上 10d。若偏移非零，d² 严格小于 4d²。另有任意 n 的 (2n)! 至少等于 2ⁿ n!。

**[Read.Weatherson.magnets](systems/parallel/Weatherson.md#magnets)**

~~~text
∀ a b c d : Bool, cosineSign a b = cosineSign c d ↔ (a = c ∧ b = d) ∨ (a = !c ∧ b = !d)
~~~

所读回译　两磁铁的方向余弦相等，当且仅当两个方向都保持，或两个方向一同反转。

T02-093　一致　余弦符号只取决于两个方向是否相同，故两次取值相等恰在方向逐一不变或两者同时反转时。

T07-041　一致　余弦符号只看两个布尔方向是否相同。保持这一关系的两种变换正是两个方向都不变或都反转。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (field flat tip shift : Int), axialCosine field (flat + shift) (tip + shift) = axialCosine field flat tip ∧ axialCosine (-field) (shift - flat) (shift - tip) = axialCosine field flat tip
~~~

现行回译　将两个中心同时平移，余弦不变。将磁铁转半圈再平移，场反向，两个中心的次序也反过来，余弦仍不变。

**[Read.Weatherson.mix](systems/parallel/Weatherson.md#mix)**

~~~text
∀ a b i j : Nat, a < b → 0 < i → 0 < j → (i+j)*a < i*a+j*b ∧ i*a+j*b < (i+j)*b
~~~

所读回译　在共同尺度上，正权重平均严格大于小的报告而小于大的报告。

T06-048　一致　两权重均正，乘去平均数的共同分母后，两边正是小值与大值各乘权重和的严格界限。

T08-033　一致　权重均正，故可把两道严格不等式各边都除以 i+j，得到加权平均严格介于 a 与 b 之间。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (a b x y : Nat), a < b → 0 < x → 0 < y → x * a + y * a = (x + y) * a ∧ x * b + y * b = (x + y) * b ∧ (x + y) * a < x * a + y * b ∧ x * a + y * b < (x + y) * b
~~~

现行回译　以两个正权重合并同一个报告仍得原值。若两报告 a、b 满足 a＜b，按这两个正权重合并，结果严格在两报告之间。

**[Read.Weatherson.mixedWorld](systems/parallel/Weatherson.md#mixedworld)**

~~~text
(∀ a : Bool, (∃ x, x = a) ∧ ∃ y, AllowedPair a y) ∧ (∃ x y, AllowedPair x y) ∧ ¬ AllowedPair true false
~~~

所读回译　两类各能单独出现，也各能有同伴，有可行的二物世界，指定的混合世界却被同类限制排除。

T05-076　一致　两个布尔值各有单项见证，也都能和同值项配对，故存在可行配对，真与假这一对则被排除。

T10-092　一致　每个布尔值单取都可实现，配对时也能取同类作伴。可行配对存在，指定的一真一假却不符合相等条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W X : Type} (atWorld : W → X → Prop) (member : (W → X → Prop) → Prop) (cube : W → Prop), (∀ (F : W → X → Prop), member F → member fun (w : W) (x : X) => ¬F w x) → (∀ (F G : W → X → Prop), member F → member G → occurs atWorld F → occurs atWorld G → ∃ (w : W), ∃ (x : X), ∃ (y : X), atWorld w x ∧ atWorld w y ∧ F w x ∧ G w y) → (occurs atWorld fun (w : W) (_ : X) => cube w) → (occurs atWorld fun (w : W) (_ : X) => ¬cube w) → ¬member fun (w : W) (_ : X) => cube w
~~~

现行回译　若有对象处在有立方体的世界，也有对象处在没有立方体的世界，满足上述两项条件的候选集就不能收进 E。

**[Read.Weatherson.modelling](systems/parallel/Weatherson.md#modelling)**

~~~text
∀ {A : Type} (s k : A → Prop) (r t : A), (s r ∧ s t) → (k r ∧ ¬k t) → ¬(∀ x, s x → k x) ∧ ∃ i j, s i ∧ s j ∧ k i ∧ ¬k j
~~~

所读回译　若瑞秋和罗斯都显出选模型的本领，瑞秋知道所选模型切题，罗斯却不知道，那么有本领不保证具有这项知识。同有本领的两人可以在这一知识上分开。

T02-032　一致　同具本领的两人一知一不知，后者反驳本领必推出知识，两人又共同见证知识上的差异。

T11-066　一致　罗斯有本领而不知道，直接反驳本领蕴涵知识。瑞秋与罗斯又共同见证有本领者在知识上有别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (skill knows : A → Prop) (bob ross : A), knows bob ∧ ¬skill bob → (¬∀ (x : A), knows x → skill x) ∧ (skill ross ∧ ¬knows ross → ¬∀ (x : A), skill x → knows x)
~~~

现行回译　鲍勃的个案表明知道切题未必有本领。若也接受罗斯有本领却不知道模型切题，反过来从本领推知这项知识也会失效。

**[Read.Weatherson.morePeople](systems/parallel/Weatherson.md#morepeople)**

~~~text
∀ {W X : Type} (d : W → X → Prop) (s t : W) (r j m : X), (∀ z, d s z → z = r ∨ z = j) → d t m → (m ≠ r ∧ m ≠ j) → (¬∀ z, d t z → z = r ∨ z = j) ∧ (∀ z, d t z → d s z → z = r ∨ z = j)
~~~

所读回译　新故事中多了不同于两人的第三者，因此“这里只有那两人”不再成立。限到原来那一群，仍无人超出二人。

T04-027　一致　旧故事的成员限于指定二人，新故事有一名二人以外的成员。只看新旧共有成员时仍受原来限制。

T11-076　一致　旧故事的成员只可能是 r 或 j，新故事却有二者之外的 m。两故事共有的成员仍限于 r 或 j。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W X : Type} (refines : W → W → Prop) (domain : W → X → Prop) (s t : W) (romeo juliet mercutio : X), (∀ (y : X), domain s y → y = romeo ∨ y = juliet) → refines s t → domain t mercutio → mercutio ≠ romeo ∧ mercutio ≠ juliet → (¬∀ (u : W), refines s u → ∀ (y : X), domain u y → y = romeo ∨ y = juliet) ∧ ∀ (u : W), refines s u → ∀ (y : X), domain u y → domain s y → y = romeo ∨ y = juliet
~~~

现行回译　有一篇续作让墨丘西奥作为第三人出场，全称地说凡出场的都是罗密欧或朱丽叶就在开头也不成立。但每次细化中，凡还属原故事的，仍为这两人之一。

**[Read.Weatherson.newEvidence](systems/parallel/Weatherson.md#newevidence)**

~~~text
∀ {T E : Type} (G : T → Prop) (D : T → T → Prop) (S : T → E → Prop), Change G D S → ∀ a b, G a → D a b → (∀ e, S b e → S a e) → ∃ e, S a e ∧ ¬ S b e
~~~

所读回译　若接受此原则，原态度合理，如今必须修正，又未增加相关材料，就至少失去过一项原有材料。

T03-061　一致　修正合理态度要求支持材料有差异。新材料全在旧集之内，差异就只能是旧有而今无的至少一项。

T12-042　一致　修正原则排除前后材料完全相同，现有材料又全属旧有。差异只可能是某项原来有而如今没有。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T E : Type} (good : T → Prop) (mustChange : T → T → Prop) (s : T → E → Prop), Change good mustChange s → ∀ (a b : T), good a → mustChange a b → (∃ (x : E), s b x ∧ ¬s a x) ∨ ∃ (x : E), s a x ∧ ¬s b x
~~~

现行回译　若原有态度合理，现在又有改变它的义务，按这条原则，至少有一项先前没有的根据现在有了，或有一项先前有的根据现在失去了。

**[Read.Weatherson.oneShot](systems/parallel/Weatherson.md#oneshot)**

~~~text
∀ s : Int, (Mutual s (100-s) ∧ 0 ≤ s ∧ s ≤ 100) ↔ s = 99
~~~

所读回译　在整数百分数里，恰好转向九十九、直行一满足对称的最优回应条件。

T01-097　一致　正的转向和直行份额都须为最优，收益相等给出转向份额为直行的九十九倍，两种纯选也都被排除。

T09-054　一致　转向占 s，直行占其余百分比。两者都出现时须收益相等，解得99与1，两个全选同一行动的端点也被排除。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (row column n : Int), 0 < n → 0 ≤ row ∧ row ≤ n → row = column → (0 < row → Stay column (n - column) ≤ Swerve column (n - column)) → (row < n → Swerve column (n - column) ≤ Stay column (n - column)) → 100 * row = 99 * n ∧ 100 * column = 99 * n
~~~

现行回译　设双方预报转向的分子为 row 与 column，正的共同分母为 n。由预测一致和最佳回应的要求，二者各为 n 的百分之九十九。

**[Read.Weatherson.particular](systems/parallel/Weatherson.md#particular)**

~~~text
∃ avoid : Bool → Bool → Prop, (∀ f, ∃ a, avoid a f) ∧ ¬ ∃ a, ∀ f, avoid a f
~~~

所读回译　可以让每件过错各有一种避免办法，却没有一种办法避开全部过错。

T04-030　一致　每件过错各能找到避免办法，而统一避开所有过错的办法不存在，两项要求针对同一种避免关系。

T12-039　一致　第一项允许避免办法随过错而变，第二项否定先固定一种办法再对全部过错有效，恰对应各有与共用之别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A E : Type} (ought : A → Prop) (effort learns : A → E → Prop), (∀ (a : A), ought a → ∃ (e : E), effort a e ∧ learns a e) ↔ ¬∃ (a : A), ought a ∧ ∀ (e : E), effort a e → ¬learns a e
~~~

现行回译　每件应做的事都能经由某种努力得知它好，等价于找不到一件应做的事，无论怎样努力都不能知道它好。

**[Read.Weatherson.prefixSum](systems/parallel/Weatherson.md#prefixsum)**

~~~text
∀ n : Nat, 3*partialBentham n + 3*2^n = 2*4^n+1
~~~

所读回译　放大后的总和乘三，加上二的 n 次幂的三倍，等于四的 n 次幂的两倍加一。

T03-060　一致　等式左侧为三倍前段和加三倍 2ⁿ，右侧为两倍 4ⁿ 再加一，系数、指数及加一的位置吻合。

T11-082　一致　递推总和与二的 n 次幂各乘三再相加，右端是四的 n 次幂乘二后加一，系数与指数都对应。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (n : Nat), partialMass n + 2 ^ n = 4 ^ n ∧ 3 * partialBentham n + 3 * 2 ^ n = 2 * 4 ^ n + 1
~~~

现行回译　Mₙ 加 2ⁿ 等于 4ⁿ。三倍 Bₙ 加三倍 2ⁿ 等于两倍 4ⁿ 加一。

**[Read.Weatherson.regress](systems/parallel/Weatherson.md#regress)**

~~~text
∀ {A : Type} (p : A → Prop) (v : A → A → Prop) (n : A → Nat), (∀ a b, v b a → n b < n a) → (∀ a b, v b a → p b) → (∃ a, p a) → ¬∀ a, p a → ∃ b, v b a
~~~

所读回译　只要有一项可评价的行动，且形成每个先行意愿本身也可评价，在给定次序下就不会有每项可评价行动都由先行意愿发动的情形。

T06-035　有差异　公式要求每次追溯先行意愿时自然数编号严格下降。中文只说先行和给定次序，未排除能无限倒推的次序。

T08-088　一致　给定次序按先行意愿的自然数序号严格更小来读。可评价项非空，其中序号最小者便不能再有可评价的先行意愿。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (assess : A → Prop) (vol : A → A → Prop), (∀ (a : A), assess a → ∃ (b : A), vol b a) → (∀ (a b : A), vol b a → assess b) → (∃ (a : A), assess a) → ∃ (a : A), assess a ∧ ∀ (n : Nat), priorVolitions vol a n
~~~

现行回译　从一项可评价的行动开始，任给回溯步数，都可以按要求逐次回到形成先行意愿的行动。

**[Read.Weatherson.roles](systems/parallel/Weatherson.md#roles)**

~~~text
KS findOut mayStart ∧ ¬ KS checkAgain mayStart ∧ KP findOut ∧ ¬ KP checkAgain ∧ (∃ a, findOut a ∧ checkAgain a) ∧ (∃ a, findOut a ∧ ¬checkAgain a) ∧ (∃ a, checkAgain a ∧ ¬findOut a) ∧ (∀ a, ∃ f, known a f ∧ relevant a f ∧ mayStart a f)
~~~

所读回译　查明允许从所有相关已知事实起步，所求还未知。核查两项全称条件都失败。两类活动有重合、各有独例，并且每项任务都有可取用的相关已知背景。

T06-041　一致　查明满足两条全称要求，核查各自不满足。交集和两个差集都有实例，每项任务又各有可用的相关已知事实。

T10-039　一致　查明同时满足起点和未知目标两项通则，核查分别不满足。交集和两侧差集都有例子，每项任务又各有可用背景。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {I : Type} (findOut checkAgain : I → Prop) (light archive colleague : I), findOut light ∧ checkAgain light → findOut archive ∧ ¬checkAgain archive → checkAgain colleague ∧ ¬findOut colleague → (∃ (i : I), findOut i ∧ checkAgain i) ∧ (¬∀ (i : I), findOut i → checkAgain i) ∧ ¬∀ (i : I), checkAgain i → findOut i
~~~

现行回译　核查与查明可以同时做。档案研究说明查明未必是核查，替同事再看说明核查未必是要查明。

**[Read.Weatherson.runs](systems/parallel/Weatherson.md#runs)**

~~~text
∀ n : Nat, stillOpen n 1 = 1 ∧ stillOpen n 2 = n+1
~~~

所读回译　还没出第一次正面的长度 n 前缀有一种，还没出第二次的有 n 加一种。

T05-072　一致　未见首次正面只有全反面一种，未见第二次还容许一次正面出现在 n 个位置之一。

T12-049　一致　没出第一次正面只许全反面，没出第二次还可在任一单独位置出正面，分别对应一种与 n 加一种。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (unit a b c d : Int), 0 < unit → b = c → 2 * (unit - b) = unit - c → b ≤ a → c ≤ d → a ≤ unit → d ≤ unit → ∀ (live B C : W → Prop) (believes : (W → Prop) → Prop), (∃ (w : W), live w ∧ B w ∧ ¬C w) → (∀ (p : W → Prop), (∃ (w : W), live w ∧ ¬p w) → ¬believes p) → 0 < a ∧ a = unit ∧ b = unit ∧ c = unit ∧ d = unit ∧ ¬believes fun (w : W) => ¬B w ∨ C w
~~~

现行回译　若 B 与 C 等概率，B 失败的概率又是 C 失败概率的一半，A 至少与 B 同样可能，D 至少与 C 同样可能，则四项概率都为一。若 B 真而 C 假仍属可能，且承认这种可能便不能相信 D，则 D 虽有概率一仍未获相信。

**[Read.Weatherson.score](systems/parallel/Weatherson.md#score)**

~~~text
∀ a p q : Nat, (abdc a p q < abcd a p q ↔ 8*a < 163*p + 40*q) ∧ (abdc a p q = abcd a p q ↔ 8*a = 163*p + 40*q)
~~~

所读回译　ABCD 比 ABDC 总分高，恰在全中权重的八倍小于成对权重的一百六十三倍加名次权重的四十倍时。等号对应平手。

T02-033　一致　两式相减，ABDC 的全中项系数多八，另两项系数分别少一百六十三和四十，恰给出胜负与平手条件。

T10-094　一致　以 ABCD 减 ABDC，全中项少八倍权重，成对与名次项分别多一百六十三倍和四十倍，正差与零差分别对应胜与平。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (g : Finish), (tableThree g).fst ≤ (tableThree Finish.abdc).fst ∧ (tableThree g).snd.fst ≤ (tableThree Finish.abcd).snd.fst ∧ (tableThree g).snd.snd ≤ (tableThree Finish.abcd).snd.snd ∧ (tableThree Finish.abcd).fst < (tableThree Finish.abdc).fst ∧ (tableThree Finish.abdc).snd.fst < (tableThree Finish.abcd).snd.fst ∧ (tableThree Finish.abdc).snd.snd < (tableThree Finish.abcd).snd.snd
~~~

现行回译　在表列六行中，ABDC 全中概率最高，ABCD 的预期成对次序和正确名次两项都最高。两行直接相比，ABDC 严格胜在全中，ABCD 在另两项都严格胜出。

**[Read.Weatherson.screening](systems/parallel/Weatherson.md#screening)**

~~~text
∀ {X J Y : Type} (w : X → J → Y), (∀ e i k, w e i = w e k) → ∀ a b i k, w a i ≠ w b k → a ≠ b ∧ ∀ j, w a j ≠ w b j
~~~

所读回译　若两项原有证成不同，遮断条件保证根据有别。把判断记录改成相同，两项证成仍不同。

T02-084　一致　遮断条件规定同一根据下记录变化不影响证成。原证成不同便要求根据不同，统一到任意记录仍有差异。

T08-016　一致　固定根据时证成不随判断记录改变，所以原证成不同迫使根据不同，且换成任一相同记录仍不同。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (warranted afterJudgment retained : E → Prop), (∀ (e : E), retained e → (afterJudgment e ↔ warranted e)) → ∀ (monday tuesday : E), retained monday ∧ retained tuesday → warranted monday → ¬warranted tuesday → afterJudgment monday ∧ ¬afterJudgment tuesday
~~~

现行回译　星期一的 p 原本有根据，到星期三依然有根据。星期二的 q 原本缺乏根据，到星期三也依然缺乏根据。

**[Read.Weatherson.secondGame](systems/parallel/Weatherson.md#secondgame)**

~~~text
∀ u d : Nat, 0 < u+d → 3*u < 5*u + d ∧ (3:Nat) > 1
~~~

所读回译　同一列分布下向下的加权总值较大，若只比较上左和下右，三又大于一。

T05-052　一致　同一非零分布下比较的是 3u 与 5u 加 d，后者大，另取两格则三大于一。

T11-061　一致　同一非零分布下，上下两值分别为 3u 和 5u＋d，后者较大。另比较指定两格则三大于一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (left right n u d : Nat), 0 < left + right → u ≤ n ∧ d ≤ n → 3 * left < 5 * left + right ∧ (5 * d + (n - d) < 3 * u ↔ n + 4 * d < 3 * u)
~~~

现行回译　按同一组正总权重比较行动，向下总占优。按消息更新列的权重，听到向上的期望高于听到向下，恰在 3u 大于 n＋4d 时。

**[Read.Weatherson.separate](systems/parallel/Weatherson.md#separate)**

~~~text
(KP findOut ∧ ¬ KS findOut (fun _ _ => False)) ∧ (¬KP checkAgain ∧ KS checkAgain (fun _ _ => True))
~~~

所读回译　若禁用一切前提，查明任务全都针对未知而 KS 失败。若放行一切前提，核查可以针对已知且 KS 成立。

T02-013　一致　查明的目标一概未知，禁用前提使 KS 失败。核查含已知目标，全部放行时 KS 成立。

T11-091　一致　禁用前提时查明任务满足 KP 却不满足 KS，放行前提时核查任务有已知目标而 KS 成立。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {I F : Type} (findOut checkAgain permitted : I → Prop) (known relevant start : I → F → Prop) (target : I → F), KS findOut permitted known relevant start → (∀ (i : I), relevant i (target i)) → (∀ (i : I), findOut i → permitted i → ¬start i (target i)) → ∀ (review : I), checkAgain review → permitted review → known review (target review) → ¬start review (target review) → KP findOut permitted known target ∧ ¬KS checkAgain permitted known relevant start ∧ ¬KP checkAgain permitted known target
~~~

现行回译　若查明可从任何相关已知事实起步，目标也相关，却不能直接拿目标当前提，那么获准查明的事尚未知。有一项获准的核查，目标已知却不能作起点，就同时违反核查版 KS 与 KP。

**[Read.Weatherson.threeMagnets](systems/parallel/Weatherson.md#threemagnets)**

~~~text
cosineSign true true = 1 ∧ cosineSign false false = 1 ∧ cosineSign false true = -1
~~~

所读回译　甲乙各得一，丙得负一。单看北极同在左边的乙丙，会把随形状变化的关系漏掉。

T02-040　一致　乙丙的场方向同为 false，形状取值不同，所得分别为一与负一。单看场方向确实区分不出两者。

T10-093　一致　乙丙的第一项同为假，第二项不同，结果就由一变为负一。只按第一项归类会漏掉这一区别，甲两项同真也得一。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (left right north : Int), left < right → 0 < north → axialCosine north left right = 1 ∧ axialCosine (-north) right left = 1 ∧ axialCosine (-north) left right = -1 ∧ axialCosine north left right ≠ axialCosine (-north) left right
~~~

现行回译　依次比较三块磁铁的场与平端指向尖端的射线，A、B 得一，C 得负一。A、C 的对应部分无法保全这个量。

**[Read.Weatherson.threeScores](systems/parallel/Weatherson.md#threescores)**

~~~text
∀ u x y : Int, let sum := fun a b => SquareLoss (3*u) a b none + SquareLoss (3*u) a b (some true) + SquareLoss (3*u) a b (some false); sum x y = sum u u + 3*((x-u)*(x-u)+(y-u)*(y-u))
~~~

所读回译　任取整数 u、x、y。用 3u 作共同尺度，分别取 x、y 作两个预报的分子。三个等权点的总损失等于两分子都取 u 时的总损失，加上 x 与 u、y 与 u 两项差的平方和的三倍。

T02-054　一致　总和逐项计入三种结果的平方损失各一次，基准取两个 u，增量恰是两个偏差平方之和的三倍。

T11-054　一致　总和逐一加入三点的平方损失，尺度和基准分别是 3u 与两项同取 u，增量为两项偏差平方和的三倍。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (yes₁ no₁ yes₂ no₂ : T → Int) (third : T), (∀ (t : T), yes₁ third + 2 * no₁ third ≤ yes₁ t + 2 * no₁ t) → (∀ (t : T), yes₂ third + 2 * no₂ third ≤ yes₂ t + 2 * no₂ t) → ∀ (a b : T), threeLosses yes₁ no₁ yes₂ no₂ third third ≤ threeLosses yes₁ no₁ yes₂ no₂ a b
~~~

现行回译　把每点的两项损失相加，再把三点相加，两个报告都取三分之一时，总损失不大于换成任何另一对报告的总损失。

**[Read.Weatherson.threeStates](systems/parallel/Weatherson.md#threestates)**

~~~text
(∀ w v, fine w v → coarse w v) ∧ (∀ w v z, fine w v → fine v z → fine w z) ∧ (∀ w v z, coarse w v → coarse v z → coarse w z) ∧ ¬(∀ w v z, fine w v → fine w z → fine v z) ∧ ¬(∀ w v z, coarse w v → coarse w z → coarse v z)
~~~

所读回译　细实验逐点缩小候选范围。两种关系沿两步均可直达。若照印文倒过来要求在后点仍保有前点全部候选，两者各有反例。

T02-070　一致　细关系逐点包含于粗关系，两者都传递。各有 w 可达 v 和 z 而 v 不可达 z 的例子，故后点未必保留原候选。

T12-009　一致　细关系包含在粗关系中，二者都传递。由同一起点可达两点却不必从前一落点到另一落点，正是最后两项。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
(∀ (w v : State), fine w v → coarse w v) ∧ (∀ (w : State), fine w w ∧ coarse w w) ∧ NestedCells fine ∧ NestedCells coarse ∧ (∀ (w v z : State), fine w v → fine v z → fine w z) ∧ (∀ (w v z : State), coarse w v → coarse v z → coarse w z) ∧ (¬∀ (w v z : State), fine w v → fine w z → fine v z) ∧ ¬∀ (w v z : State), coarse w v → coarse w z → coarse v z
~~~

现行回译　细实验逐点缩小候选范围。两项实验都自反、嵌套，且从候选点再有可能到的状态，在起点仍有可能。若按页 8 印出的包含方向，两个实验都不满足。

**[Read.Weatherson.throughUse](systems/parallel/Weatherson.md#throughuse)**

~~~text
∀ {I X Y Z : Type} (m : I → X) (u : I → Y) (s : I → Z), Factors u m → Factors (fun t => (u t,m t)) s → Factors u s
~~~

所读回译　若使用相同保证心态相同，且两者合在一起足以固定意义，那么使用相同已足以固定意义。

T05-058　一致　相同使用先给出相同心态，二者组成的有序对遂相等，由第二个条件得相同意义。

T12-007　一致　两处使用相同便有相同心态，合成的有序对也相同，故可按第二个条件推出意义相同。

现行回译　若用法相同已保证心态相同，用法和心态合起来能确定的意义，单凭这种用法便能确定。

**[Read.Weatherson.tooThin](systems/parallel/Weatherson.md#toothin)**

~~~text
∀ {I X Y Z : Type} (u : I → X) (n : I → Y) (r : I → Z) (a b : I), u a = u b → n a = n b → r a ≠ r b → ¬ Factors (fun t => (u t,n t)) r
~~~

所读回译　给定那样一对解释，仅凭前两项不能确定第三项。

T06-030　有差异　公式要求该对解释的前两项分别相同而第三项有别，中文的“那样一对”没有交代这三个条件。

T07-004　一致　把“那样一对”读作两解释的 u、n 分别相等而 r 不同，便恰好否定相同输入总给相同输出。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {L A : Type} (spoken : L → Prop) (response : A → Prop) (rationalises : L → A → Prop) (ordinary mathematical : L), (∀ (l : L), spoken l → ∀ (a : A), response a → rationalises l a) → (∃ (a : A), response a ∧ rationalises ordinary a ∧ ¬rationalises mathematical a) → ¬spoken mathematical ∧ ordinary ≠ mathematical
~~~

现行回译　若所说语言须能说明这些反应的合理性，其中一项在日常释义下可解释而在数学释义下不可解释，便排除了数学释义，两种释义也确有分别。

**[Read.Weatherson.twoScores](systems/parallel/Weatherson.md#twoscores)**

~~~text
(∀ t, SquareLoss 6 3 3 (some t) = 18 ∧ SquareLoss 6 2 2 (some t) = 20) ∧ SquareLoss 6 3 3 none = 18 ∧ SquareLoss 6 2 2 none = 8
~~~

所读回译　有确定结果的两点，均分的损失为十八，各给三分之一的损失为二十。两句都未成立的点，前一损失仍为十八，后一损失降至八。

T06-067　一致　以六为尺度，均分是各三、三分之一是各二。两个确定结果下损失分别为十八和二十，空结果下为十八和八。

T08-023　一致　两种确定结果下，均分和各给三分之一的损失分别为十八和二十。空结果下则为 3²+3² 和 2²+2²。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {T : Type} (yes no : T → Int) (half third : T), yes half + no half < yes third + no third → yes third + 2 * no third < yes half + 2 * no half → (yes half + no half < yes third + no third ∧ no half + yes half < no third + yes third) ∧ no third + no third < no half + no half
~~~

现行回译　在 x₂ 和 x₃ 各有一句成立，各报二分之一的损失较低。在 x₁ 两句均未成立，各报三分之一的损失较低。

**[Read.Weatherson.twoTravellers](systems/parallel/Weatherson.md#twotravellers)**

~~~text
recalled Route.sati ∧ recalled Route.joe ∧ recalled Route.hugh ∧ retained Route.sati ∧ ¬retained Route.joe ∧ ¬retained Route.hugh ∧ ¬Factors recalled retained
~~~

所读回译　三人都仿佛记得走山路，只有萨蒂在给定条件下保有这条根据。现有的这一种印象不能单独决定传递。

T06-036　一致　三人都有回忆印象而只有萨蒂保留根据，故相同印象不能保证保留情况相同，末项也已涵盖。

T11-023　一致　三人的 recalled 都成立，retained 仅萨蒂成立，故有相同印象而传递结果不同的两人。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A E : Type} (evidence : A → E) (mayBeConfident : A → Prop) (sati joe : A), (∀ (a b : A), evidence a = evidence b → (mayBeConfident a ↔ mayBeConfident b)) → mayBeConfident sati → ¬mayBeConfident joe → ∀ (localism : Prop), (localism → evidence sati = evidence joe) → evidence sati ≠ evidence joe ∧ ¬localism
~~~

现行回译　萨蒂和乔的证据必有分别。若只看当下的理论给两人算入同样的证据，这种理论就和前面几项判断抵触。

**[Read.Weatherson.units](systems/parallel/Weatherson.md#units)**

~~~text
∀ u d g l k : Nat, 0 < k → (Prefers u d (g*k) (l*k) ↔ Prefers u d g l)
~~~

所读回译　得、失同乘一个正整数，严格有利的比较不变。

T04-095　一致　严格有利要求加权损失小于加权收益。得失同乘一个正整数后，不等式两边的共同正因子可以约去。

T09-060　一致　偏好比较的是加权损失严格小于加权收益。两个乘积都添同一个正因子，严格不等式双向保持。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (yes no actP actNotP otherP otherNotP : Int), weightedPayoff yes no otherP otherNotP < weightedPayoff yes no actP actNotP ↔ no * (otherNotP - actNotP) < yes * (actP - otherP)
~~~

现行回译　第一方案的加权效用严格较高，恰好要求在 p 下多得的效用乘 p 的权重，大于在非 p 下少得的效用乘非 p 的权重。

**[Read.Weatherson.vocabulary](systems/parallel/Weatherson.md#vocabulary)**

~~~text
∃ p q r s : Bool → Nat, p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ (∀ x, weighted p q 3 1 x = weighted r s 4 0 x) ∧ (∀ x, weighted p q 1 3 x = weighted r s 0 4 x) ∧ (∀ f, f = p ∨ f = q ∨ f = r ∨ f = s → f true + f false = 4)
~~~

所读回译　两套各含两个相异主题的词频表可以不是彼此换名，却给两篇文章逐词相同的重建值。各主题总量均为四。

T06-089　有差异　公式指定两篇分别用三比一对四比零、一比三对零比四重建。中文只说重建值相同，省去了两次配重限制。

T10-045　有差异　中文只要求两套重建逐词相同，遗漏了第一套须按 3∶1 和 1∶3 混合、第二套须按 4∶0 和 0∶4 配比的限制。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
listedWeight = 9738 ∧ 129 * (listedWeight * 10 ^ 35) < 20000 * rationalMass ∧ 20000 * rationalMass < 131 * (listedWeight * 10 ^ 35) ∧ 20000 * rationalMass < 129 * (10000 * 10 ^ 35) ∧ 2413 * 116 < 20000 * 14 ∧ 20000 * 14 < 2415 * 116
~~~

现行回译　七项权重和为 0.9738。以这七项为分母，预测频率在 0.00645 与 0.00655 之间。若直接保留七项乘积的和，它小于 0.00645。实测的 14/116 落在 0.12065 与 0.12075 之间。

**[Read.Weatherson.zeroEvent](systems/parallel/Weatherson.md#zeroevent)**

~~~text
∀ d : Nat, 0 < d → ∃ a b : Nat, a ≤ d ∧ b ≤ d ∧ (0:Nat)*a = 0 ∧ 0*b = 0 ∧ a ≠ b
~~~

所读回译　任取正分母，零乘分子等于零这一条件容许至少两个不同的单位区间内的值。

T05-084　一致　两个不同自然数分子都不超过同一正分母，故给出区间内不同值，零乘任一分子都得零。

T07-049　一致　分子为不超过同一正分母的自然数，故对应单位区间内的值。零乘两个不同分子都可得零。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (num den : Nat), 3 * num = 2 * den → (∀ (s : EndOfTosses), hitsThreshold num den s ↔ s = EndOfTosses.never) ∧ ¬positiveCoinEvent (hitsThreshold num den)
~~~

现行回译　给定总均值为三分之二，实验后的均值达到或超过三分之二，当且仅当永远不出反面。因此达到门槛的事件不含任何有限次出反面的情形，概率为零。

**[Read.Wittgenstein.boxes](systems/parallel/Wittgenstein.md#boxes)**

~~~text
∀ {I B A Y : Type} (g : (I → Option B) → A → Y), (∀ u v a, g u a = g v a) → ∃ f : A → Y, (∀ u a, g u a = f a) ∧ ∀ h : A → Y, (∀ u a, g u a = h a) → ∀ a, h a = f a
~~~

所读回译　若改变所有人的盒中物都不改玩法，就有唯一的逐项结果函数可以略去整栏盒内资料。

T05-088　一致　固定玩法项后任换整栏盒中资料结果不变，存在略去该栏的函数，且任何另一表示都与它逐点相等。

T12-017　一致　固定玩法参数时任换盒内资料都同值，故可略去盒内资料。任何同样复现结果的函数都与所取函数逐项相同。

现行回译　给定一项玩法。若任意改动各人盒中的内容，余下条件相同时结果始终一样，就可以只从余下条件得到结果。任何这样给结果的办法都逐项相合。

**[Read.Wittgenstein.contextLevels](systems/parallel/Wittgenstein.md#contextlevels)**

~~~text
∀ n : Nat, 0 < n → ∃ w g light dim : Nat, g < w ∧ dim < light ∧ g * light = w * dim ∧ g = n ∧ 0 < dim
~~~

所读回译　给定一个正灰度，可选更高的白度与两档正照明，使灰乘强光与白乘弱光相等。

T06-031　一致　先给正灰度再选白度与两档光照，白度较高、强光大于正的弱光，两项指定乘积相等。

T09-041　一致　灰度必须等于所给正数，白度严格更高。弱光为正且低于强光，灰配强光的乘积恰等于白配弱光。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Spot Patch Colour : Type} (patch : Spot → Patch) (surface : Spot → Colour) (brighter : Patch → Patch → Prop), (∀ p, ¬ brighter p p) → ∀ (white grey : Colour), white ≠ grey → ∀ (dim lit shine rest : Spot), patch dim = patch lit → surface dim = white → surface lit = grey → brighter (patch shine) (patch rest) → surface shine = surface rest → (∃ x y, patch x = patch y ∧ surface x ≠ surface y) ∧ (∃ x y, surface x = surface y ∧ patch x ≠ patch y)
~~~

现行回译　暗处与亮处按第一种看法同色，在各自环境里却一白一灰。白桶的高光和其余部分有明暗之别，桶面所显的颜色却相同。两种「相同」各有其用处，一种成立时，另一种未必成立。

**[Read.Wittgenstein.diagonal](systems/parallel/Wittgenstein.md#diagonal)**

~~~text
∀ {X : Type} (F : X → X → Prop), (∃ a b, F a b) ↔ twoPlaces F ∨ ∃ c, F c c
~~~

所读回译　允许重复取值的存在断言相当于有异物成对满足条件，或有同一物独占两处满足条件。

T04-094　一致　任一满足关系的有序对按两项是否相同分为异物配对和同物重复。两类中的任一见证也都满足原存在式。

T07-069　一致　原来的两个存在量词允许见证重合。分开看就得到一对不同对象满足关系，或某对象与自身满足关系。

现行回译　有 x 和 y 满足关系 r，容许两处同值，恰好等于有两个不同的对象满足 r，或有某个对象同自身满足 r。

**[Read.Wittgenstein.diary](systems/parallel/Wittgenstein.md#diary)**

~~~text
∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∃ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i
~~~

所读回译　至少记过一次，且每次记录都有血压上升。给这批记录另添一栏，次次标成「认对」或次次标成「认错」，血压上升的记录都还在。

T01-077　一致　两种标注分开选择，分别使全部记录标对或标错。原记录非空且每次血压都升，故仍有上升记录。

T08-029　一致　记录非空且都伴随升压。两种标记分别在所有记录上为真和为假，都保留了升压这一共同事实。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {D : Type} (occasion entry rise announce : D → Prop), Reliable occasion rise → (∀ d, entry d ↔ occasion d) → (∀ d, announce d ↔ entry d) → (∃ d, entry d) → Reliable announce rise ∧ (∀ recognized : D → Prop, (∀ d, entry d → ¬ recognized d) → (∃ d, announce d ∧ rise d ∧ ¬ recognized d) ∧ ¬ Reliable announce recognized)
~~~

现行回译　把从仪表学到的对应沿用于报告。引起记号 E 的场合总有血压上升，写 E 和据此作报告又同在这些场合，报告就总能说中上升。若至少记过一回，即使每回都算认错，也有说中上升而未认对的一回，报告便不能保证认对了感觉。

**[Read.Wittgenstein.dictionary](systems/parallel/Wittgenstein.md#dictionary)**

~~~text
indexA 1 = some 1 ∧ indexF 1 = some 2 ∧ indexF 2 = some 3 ∧ indexW 1 = some 2 ∧ indexW 2 = some 1 ∧ indexW 3 = some 3 ∧ ¬ ∃ o : Nat → Option Nat, o 1 = some 1 ∧ o 1 = some 2
~~~

所读回译　从零计位。第二位按字母放 Altar，按两种并族办法放 Alter。纯并族把 Altertum 接在它后面，实表抽样把 Altar 放在这两者之间。同一位置无法兼收两个不同编号。

T06-068　一致　字母表第二位为编号一，两并族表均为二。编号三在纯并族中紧随二，实表中间插入一，单一位置也不能兼取一和二。

T08-052　一致　从零编号，字母表第二位为 1，两种并族表自第二位起分别为 2、3 和 2、1、3，单值位置不能兼取 1、2。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
Selection = Proposed ∧ Selection.join ≠ Alphabetic ∧ Selection.join ≠ Together ∧ (∀ w, w ∈ Selection.join ↔ w ∈ Alphabetic)
~~~

现行回译　从原词表那几行摘出这五个词，留下三组。alt 和 Alter 同组，Altar 单列，Altertum 和 altertümlich 同组。顺次读下来的次序与纯按字母、纯按词族都不同，五个词和原来的字母表逐一相合。

**[Read.Wittgenstein.discriminate](systems/parallel/Wittgenstein.md#discriminate)**

~~~text
∀ {I W : Type} (P : I → W → Bool) (F : (I → Bool) → Bool) (a b : W), distinction (fun w => F (fun i => P i w)) a b → ∃ i, distinction (P i) a b
~~~

所读回译　只要复合判断分开两种情形，就至少有一项输入判断分开这两种情形。

T05-003　一致　复合输出在同一对情形上不同，结论只需某个输入在这对情形上取值不同。

T11-086　一致　若每项输入在这两种情形下都相同，同一函数的输出也相同，所以输出有别就要有一项输入有别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (n : Nat) (p : Fin n → W → Mark) (x y : W), (∃ table : (Fin n → Mark) → Mark, distinction (fun w => table (fun i => p i w)) x y) ↔ ∃ i, distinction (p i) x y
~~~

现行回译　对两种给定的情形，能找到一个这样的函数把二者分开，当且仅当有一个自项已经能把它们分开。

**[Read.Wittgenstein.escape](systems/parallel/Wittgenstein.md#escape)**

~~~text
∀ A : Nat → Nat → Bool, ∀ i, evade A i ≠ A i i ∧ evade A ≠ A i
~~~

所读回译　给定整张表，取第 i 行第 i 格的反值为新列的第 i 项。对任一指定行，就在这一位不合，整列也不等于该行。

T01-091　一致　对每一行，取反的对角格恰给出新列与该行不等的具体位置，从而二者整列不等。

T12-081　一致　新列第 i 项取对角格的布尔反值，在这一项上必与第 i 行相异，因而对每一行都有整列不相等的根据。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (rows : Nat → Nat → Digit) (out : Nat → Digit), (∀ i, Change (rows i i) (out i)) → ∀ i, out i ≠ rows i i ∧ out ≠ rows i
~~~

现行回译　把每一位看成一个十进数字。若新列的第 i 位由第 i 行第 i 位加一或减一而来，则这一位和原位有别，因而新列不同于第 i 行。对每一行都如此。

**[Read.Wittgenstein.exactlyOne](systems/parallel/Wittgenstein.md#exactlyone)**

~~~text
∀ {X : Type} (P : X → Prop), (∃ c, P c ∧ ∀ z, P z → z = c) ↔ ((∃ x, P x) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

所读回译　恰有一项合格，等于至少一项合格，另找不到不同的两项都合格。

T06-050　一致　右侧先保证存在合格项，再排除由两个不同合格项构成的有序对，合起来正是左侧的存在且唯一。

T11-070　一致　twoPlaces 要求两个位置所填对象相异。排除两个不同的合格者再加上存在性，恰得唯一合格者。

现行回译　恰有一个对象满足条件，等价于至少有一个满足，而且找不到两个不同的满足者。

**[Read.Wittgenstein.family](systems/parallel/Wittgenstein.md#family)**

~~~text
(∀ i j, ∃ k, feature i k ∧ feature j k) ∧ ¬ ∃ k, ∀ i, feature i k
~~~

所读回译　给三个对象各去掉同号特征，任意两项仍有共享特征，却没有一项所列特征贯穿全体。

T03-093　一致　三项各缺同号特征，任意两项可取一个异于双方的编号。每个特征又被同号对象排除，故无全体共有者。

T12-040　一致　对象只缺同号特征。三个编号中总能找到有别于指定两个对象号的编号，但任一特征都会被同号对象排除。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {X F : Type} (shows : X → F → Prop) (a b : X), Related shows a b → Related shows b a ∧ (∀ c f, shows b f → shows c f → Related shows a c) ∧ (¬ (∃ f, shows a f ∧ shows b f) → ¬ ∃ f, ∀ x, Related shows a x → shows x f)
~~~

现行回译　两项因共享某一特征而直接相连，或经别项间接相连，便可以反向追溯。末项和新项又有相似，联系就能延伸。若已相连的两端没有一项共同特征，则与起点相连的项也不可能全具备同一特征。

**[Read.Wittgenstein.floorTiles](systems/parallel/Wittgenstein.md#floortiles)**

~~~text
rect 15 18 = 270 ∧ rect 18 15 = 270 ∧ ∃ i j, rect i j = 270 ∧ i ≠ 15 ∧ i ≠ 18
~~~

所读回译　两边相乘得二百七十，换序也如此，另有不同边长也给出同一数量。

T01-034　一致　题给的十五与十八交换次序仍乘得二百七十，另一组的首边排除这两个数，因而确为不同边长。

T10-007　一致　题中的两边为十五和十八。新乘积仍为二百七十，第一边排除原来的两个数，因而换序不算新例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Stone : Type} (slab : Stone → Prop) (items : List Stone), CountOut slab (15 * 18) items → items.length = 270 ∧ (∀ s, s ∈ items → slab s)
~~~

现行回译　照十五乘十八所得的数目，每步另取一块板，点出的清单恰有二百七十项，每一项都是板。

**[Read.Wittgenstein.glass](systems/parallel/Wittgenstein.md#glass)**

~~~text
(∀ c : Paint, c = Paint.white ∨ c = Paint.black → wash c = c) ∧ (∀ c, wash c = Paint.white ∨ wash c = Paint.black ∨ wash c = Paint.grey) ∧ (∃ c, wash c ≠ c)
~~~

所读回译　一张四色表可以保持纯白、纯黑两项不动，让所有输出都只剩黑白灰，并有一项真的改变。

T01-024　一致　四色中的蓝被改成灰，白黑保持原色，所以输出只含白黑灰且至少发生一次改变。

T12-016　一致　洗色表将蓝改成灰，白和黑各自不变。四种输入的输出都在黑白灰内，也有确实改色的实例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Colour : Type} (white black : Colour) (grey : Colour → Prop) (view : Colour → Colour), view white = white → view black = black → (∀ c, c ≠ white → c ≠ black → grey (view c)) → (∀ {Spot : Type} (picture : Spot → Colour), Drawing white black picture → view ∘ picture = picture) ∧ (∀ {Spot : Type} (picture : Spot → Colour) x, view (picture x) = white ∨ view (picture x) = black ∨ grey (view (picture x)))
~~~

现行回译　若透过玻璃看，白与黑各自不变，其余颜色都呈某种灰色，那么任何黑白图案逐处都不变。任何图案透过它看，各处只呈白、黑或某种灰。

**[Read.Wittgenstein.glove](systems/parallel/Wittgenstein.md#glove)**

~~~text
(∀ p q : Point4, distance4 (turn4 p) (turn4 q) = distance4 p q) ∧ (∀ x y z : Int, turn4 (turn4 (x,y,z,0)) = (x,y,-z,0) ∧ (z ≠ 0 → (turn4 (x,y,z,0)).2.2.2 ≠ 0))
~~~

所读回译　在第三和第四坐标构成的平面中转四分之一周，保持每对整点的距离平方。原空间中的点转两回便回到原空间，第三坐标变号。若它起初非零，转完第一回时已经离开原空间。

T06-078　一致　第三、四坐标作四分之一周旋转且保距，第四坐标初为零时转两次得第三坐标取负，初始第三坐标非零则一次即离开。

T07-021　一致　后两坐标从 (z,w) 变为 (−w,z)，保持平方距离。从 (z,0) 出发，一转得 (0,z)，再转得 (−z,0)。

现行回译　在第三、第四坐标构成的平面里转四分之一周，整点间的距离平方不变。原空间的点转两次回到原空间，第三个坐标变号。初始第三坐标非零的点转完第一回已在原空间之外。

**[Read.Wittgenstein.intermediates](systems/parallel/Wittgenstein.md#intermediates)**

~~~text
∀ n : Nat, 0 < n → ∃ d : Nat → Nat × Nat, d 0 = (1,1) ∧ d n = (n+1,1) ∧ (∀ i, (d (i+1)).1 = (d i).1 + 1) ∧ ∃ t : Bool → Nat → Nat, t true 0 < t true n ∧ t false n < t false 0
~~~

所读回译　对任一正整数 n，能排出一列半轴长度。第 0 项为（1，1），第 n 项为（n＋1，1），沿序列每走一步第一项长度就加一。另可配上两套年表，一套把起点放在第 n 项之前，另一套把它放在第 n 项之后。

T05-065　一致　第零项和第 n 项的半轴对及第一坐标逐步加一均一致，两套年表仅对这两项规定相反先后。

T10-055　一致　序列起点和第 n 项的两轴均已指定，中间仅要求第一轴逐步加一。两套年表分别正排和倒排这两个端点。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P L : Type} [_addition : Add L] [_order : LE L] (d : P → P → L), (∀ a b, d a b = d b a) → (∀ a b c, d a b ≤ d a c + d c b) → (∀ a b c : L, (a + b) + c = a + (b + c)) → (∀ a b c : L, b ≤ c → a + b ≤ a + c) → (∀ a b : L, a + a = b + b → a = b) → ∀ (f : P) (r : L), (∀ g x, Oval d f g r x → d x f + d x f ≤ (r + r) + d f g ∧ r + r ≤ (d x f + d x f) + d f g) ∧ (∀ x, Oval d f f r x ↔ d x f = r)
~~~

现行回译　取两个焦点。椭圆上每一点到两焦点的距离之和都是半长轴的两倍。到第一焦点的距离加倍后，与这个和相差至多一个焦距。焦点重合时，曲线上的点恰是到该点距离等于半长轴的点。

**[Read.Wittgenstein.noneOrJust](systems/parallel/Wittgenstein.md#noneorjust)**

~~~text
∀ {X : Type} (P : X → Prop) (c : X), (∀ x, P x → x = c) ↔ (((∃ x, P x) → P c) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

所读回译　凡合格的都是 c，等价于若有合格者则 c 合格，并且找不到两个不同的合格者。

T03-066　一致　凡合格者皆为 c 容许无人合格。有实例时 c 必合格，排除两个不同的合格者就能反推全都等于 c。

T09-053　一致　有合格者时须包括 c，且不能有互异的两名合格者，合起来恰使凡合格者都等于 c，也容许无人合格。

现行回译　凡满足条件的都是 a，恰好等于若有满足者则 a 满足，而且没有两个不同的对象都满足。

**[Read.Wittgenstein.onePlace](systems/parallel/Wittgenstein.md#oneplace)**

~~~text
(∃ a b : Unit, a = b) ∧ ¬ twoPlaces (fun a b : Unit => a = b)
~~~

所读回译　在单对象域上两处都填该对象就可满足相等，规定两处必须填异物则不能。

T04-060　一致　单元素域里两个位置可以同取唯一元素，故相等可满足。另加两位置取值相异的要求后就没有见证。

T11-074　一致　单对象可在两个位置重复使用而相等。要求两处必须取不同对象时，便没有符合的填法。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A : Type} (r : A → A → Prop), ((∃ x y, r x y ∧ x = y) ↔ ∃ x, r x x) ∧ (((∃ x y, r x y) ∧ ¬ twoPlaces r) ↔ ((∃ x, r x x) ∧ ¬ twoPlaces r))
~~~

现行回译　存在满足关系而取值相等的一对，等价于有一个对象同自身满足该关系。在没有互异的一对满足关系时，容许重复取值的存在句也恰好由这一项成立。

**[Read.Wittgenstein.phrase](systems/parallel/Wittgenstein.md#phrase)**

~~~text
∃ sense : Bool → Nat, ∃ delivery : Bool → Bool, sense true = sense false ∧ delivery true ≠ delivery false ∧ ¬ ∃ f : Nat → Bool, ∀ a, f (sense a) = delivery a
~~~

所读回译　可以给两种说法记下同一消息和不同的诵读方式。在这个例子里，没有一个函数能单凭消息逐一还原两种说法各自的读法。

T01-096　一致　两种说法给消息函数相同的值，给诵读函数不同的值，因此仅以消息为输入的函数不能同时还原两项。

T07-037　一致　同一消息值要被映到两个不同诵读值，违反函数对同一输入只给一个输出的要求。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (s poem : List W) (sameThought samePoem : List W → Prop), Replaceable sameThought s → (∀ t, samePoem t → ∀ i : Nat, AtWord t i = AtWord poem i) → (∃ t, sameThought t ∧ ∃ i : Nat, AtWord t i ≠ AtWord s i) ∧ ¬ Replaceable samePoem poem
~~~

现行回译　若同一个思想能换一句话说，就有另一种表达，至少有一处所用的词或有无这个词不同。若传达一首诗所表达的东西须合于原来每一处的用词，便找不出另一个词序列来替代。

**[Read.Wittgenstein.poles](systems/parallel/Wittgenstein.md#poles)**

~~~text
∀ {W : Type} (p : W → Bool) (v w : W), (distinction (fun t => !(p t)) v w ↔ distinction p v w) ∧ p v ≠ !(p v)
~~~

所读回译　原句在两种情况给不同真值，否定句也给不同真值，反过来也一样。但每一处的真值恰好相反。

T03-036　一致　否定前后，两处取值相异这一关系等价。对任意单独一处，原真值又与否定所得的值相反。

T09-011　一致　两处原值有别恰在两处否定值有别时成立。任取一处，其布尔值又与自身否定相异。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {W : Type} (p : W → Mark) (x y : W), (distinction (fun w => opposite (p w)) x y ↔ distinction p x y) ∧ p x ≠ opposite (p x) ∧ (fun w => opposite (opposite (p w))) = p
~~~

现行回译　任取两种情形，否定句能用真假分开它们，恰在原句也能分开它们时。就任一情形看，否定取得相反的一极。再否定一次，各处都回到原来的极。

**[Read.Wittgenstein.pupil](systems/parallel/Wittgenstein.md#pupil)**

~~~text
(∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2006
~~~

所读回译　从零开始，至第五百步为二倍步数。接下来二百五十步每次加四，到两千后第一步加六。

T03-073　一致　前段在第 500 步达到 1000，此后 250 步每步加四而至 2000，第 751 步的 2006 正多六。

T11-042　一致　前五百步每次加二至一千，接着二百五十步每次加四至两千，第七百五十一步明确给出两千零六。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (step : Nat → Nat), (∀ n, n < 1000 → step n = n+2) → (∀ n, 1000 ≤ n → n < 2000 → step n = n+4) → (∀ k, 2*k ≤ 1000 → Run step k = 2*k) ∧ Run step 500 = 1000 ∧ Run step 501 = 1004 ∧ Run step 502 = 1008 ∧ Run step 503 = 1012 ∧ Run step 501 ≠ 1002
~~~

现行回译　照比较所用的口令，从零开始，一千以前每步加二，一千至不足两千时加四。两倍步数不超过一千时，所写的数总是步数的两倍。第五百步写一千，随后三步写一千零四、一千零八、一千零一十二。第一步续答便同通常应写的一千零二有别。

**[Read.Wittgenstein.rain](systems/parallel/Wittgenstein.md#rain)**

~~~text
∃ rainAt : Bool → Nat → Prop, (∀ t, ∃ s, t < s ∧ rainAt true s) ∧ (∀ s, rainAt true s ↔ rainAt false s) ∧ ¬ rainAt true 0
~~~

所读回译　可以每次仪式后某时有雨，且举行和不举行在所有时刻的天气都一样，并有一时确实无雨。

T03-030　一致　同一雨况安排中，每个时刻之后都有雨，举行与未举行两者逐时降雨情况相同，并在时刻零给出无雨实例。

T11-013　一致　任一时刻之后均有雨，两个方案在每一时刻降雨与否相同。公式用零时见证中文所说的一时无雨。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Time : Type} (later : Time → Time → Prop) (wet spell : Time → Prop), ((∀ t, ∃ u, later t u ∧ wet u) ↔ ∀ dates, FollowedByRain later wet dates) ∧ ((∀ t, ∃ u, later t u ∧ wet u) → FollowedByRain later wet spell)
~~~

现行回译　从任何时刻往后都能等到雨，等价于任取一组日子，从其中每一天往后都能等到雨。这样看来，专取施咒求雨的日子也会得到同一结果。

**[Read.Wittgenstein.report](systems/parallel/Wittgenstein.md#report)**

~~~text
(∀ s : Bool → Bool, (∀ a b, s a = s b → a = b) → ∀ t a b, s a = t → s b = t → a = b) ∧ ∃ a b : Bool, id a = (!b) ∧ a ≠ b
~~~

所读回译　用同一套一一可辨的二色报告规则，同一句答语只合一种颜色。若可换成对调编码，同句也能配不同色。

T06-027　一致　同一个单射编码下答语相同就要求颜色相同，改用恒等与取反两套编码则有不同颜色对应同一答语。

T09-037　一致　同一单射下输出相同就迫使输入相同。换用原码和反码，两种不同颜色可给出同一句答语。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Case Colour : Type} (live : Case → Prop) (seen intended : Case → Colour) (german remembered : Colour), (∀ c, live c → intended c = german) → (∀ c, live c → intended c = seen c) → remembered = german → (∀ c, live c → remembered = seen c) ∧ (∀ c d, live c → live d → seen c = seen d)
~~~

现行回译　把听到的答语固定下来。若对方使用该色名时所指的正是德语中它指的颜色，所报也是自己所见，我又没有记错词义，那么照此理解，所见颜色就与我记得的词义相符。满足这些条件的不同读法在这一点上相合。

**[Read.Wittgenstein.routes](systems/parallel/Wittgenstein.md#routes)**

~~~text
∀ t : Bool → Nat, (∃ r, shortest t r) ∧ ¬ ∃ r, ∀ f : Bool → Nat, shortest f r
~~~

所读回译　对每一种给两条路安排自然数用时的办法，总有一条路不慢于另一条。却没有哪条路在所有安排下都不慢于另一条。

T02-076　一致　最短只要求用时不多于另一路，允许并列。每种安排各有最短路，找不到跨所有安排固定最短的一条。

T09-032　一致　每种用时函数可有自己的最短路线，允许并列。将路线先固定再遍历所有用时函数的存在断言则被否定。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Road Time : Type} (leads : Road → Prop) (duration : Road → Time) (sooner : Time → Time → Prop), (∀ x y, x = y ∨ sooner x y ∨ sooner y x) → (∀ x y, sooner x y → ¬ sooner y x) → ∀ (r : Road), Quickest leads duration sooner r ↔ leads r ∧ ¬ ∃ q, leads q ∧ sooner (duration q) (duration r)
~~~

现行回译　设各条路的用时能分出长短或相等，短于的关系不能倒过来同时成立。那么一条路能到目的地且用时不多于其他可行路线，恰好等于这条路能到，且没有一条可行路线用时更少。

**[Read.Wittgenstein.rows](systems/parallel/Wittgenstein.md#rows)**

~~~text
∀ u v : Bool, (∃ c, row c = (u,v)) ↔ ¬ (u = true ∧ v = true)
~~~

所读回译　用红、蓝、其他三个标签，能够读出的红蓝真值对恰好是除两真之外的三行。

T04-056　一致　红、蓝、其他依次给出真假、假真、假假。存在读出某行的标签恰好等价于该行不同时取真。

T11-069　一致　红、蓝、其他依次给出真假、假真、假假，任何标签都不会同时是红和蓝，恰缺两真一行。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Case Colour : Type} (atPT : Case → Colour) (r b : Colour), r ≠ b → (∃ w, atPT w = r) → (∃ w, atPT w = b) → (∃ w, atPT w ≠ r ∧ atPT w ≠ b) → ∀ (u v : Mark), (∃ w, Answers u (atPT w = r) ∧ Answers v (atPT w = b)) ↔ (u = .T ∧ v = .F) ∨ (u = .F ∧ v = .T) ∨ (u = .F ∧ v = .F)
~~~

现行回译　设一处此刻只能取一种颜色，红和蓝有别，能有红、能有蓝、也能两色皆非。可实现的真假组合恰有红真蓝假、红假蓝真、红假蓝假三行。

**[Read.Wittgenstein.school](systems/parallel/Wittgenstein.md#school)**

~~~text
∃ first peer : Bool → Bool → Bool, (∀ w i, (first w i || peer w (!i)) = true) ∧ (∀ i, first true i ≠ first false i) ∧ (∀ w i, peer w i = first w i)
~~~

所读回译　两名学生只有一位会写，也恰是他会改。在两种班况下能写对的人互换，改后两张纸上却都对。

T02-015　一致　互改能力与初答能力相同，两纸都对排除全员不会。若两人都会，换班况后便全不会，故恰有一人会。

T07-018　一致　每人改错能力同写对能力。每班至少一人写对，又逐人随班况反转，故每班恰一人写对并能改对另一张。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {P : Type} (checks : P → P → Prop) (a b : P), a ≠ b → checks b a → (¬ (∀ q, Contributors checks a q → q = a) ∧ (AllPeers checks ↔ ∀ p q, Contributors checks p q) ∧ ((∀ c, checks c a → c = b) → (∃ c, c ≠ a ∧ c ≠ b) → ¬ AllPeers checks))
~~~

现行回译　把作者和参与批改的同学都计入。B 参与了 A 的卷子，便不能说参加者只有 A。每人批改其余所有人的作业，恰好等于每份卷子都有全班参与。若 A 的卷子只交 B 批改，班里还有别的同学，就没有做到这一点。

**[Read.Wittgenstein.shared](systems/parallel/Wittgenstein.md#shared)**

~~~text
∀ {X : Type} (a b : X), a ≠ b → (∃ T : (X → Prop) → Prop, (∃ p, T p) ∧ ∀ p, T p → (p a ↔ p b)) ∧ ¬ (∀ p : X → Prop, p a ↔ p b)
~~~

所读回译　两异物可以在一个非空的测试族中项项相同，却不能对所有 Lean 谓词都如此。与 a 相等本身就能分开它们。

T04-086　一致　非空测试族可只含对两者同判的谓词。全体谓词还包括与a相等这一项，凭两物相异就能直接区分。

T07-015　一致　测试族可只含一个恒真谓词，使两物表现一致。若扩大到全部谓词，与 a 相等这项测试就会区分它们。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {A P H : Type} (pred : P → A → Prop) (higher : H → A → Prop) (a b : A), ((∀ p, pred p a ↔ pred p b) ↔ (PMEqual pred a b ∧ PMEqual pred b a)) ∧ (¬ PMEqual pred a b → ¬ ∀ p, pred p a ↔ pred p b) ∧ ((∀ q, ∃ p, ∀ x, higher q x ↔ pred p x) → PMEqual pred a b → ∀ q, higher q a → higher q b)
~~~

现行回译　在所取的谓词性函数范围内，a 和 b 逐项同具或同缺，恰好等于从 a 到 b 和从 b 到 a 的传递都成立。若用前一传递的否定表示相异，就不能又使它们逐项相合。若每一高阶性质都有外延相同的谓词性函数作代表，从 a 到 b 的传递也适用于这些高阶性质。

**[Read.Wittgenstein.shelf](systems/parallel/Wittgenstein.md#shelf)**

~~~text
∃ l r : Bool → Nat, (∀ b, l b < 2 ↔ r b < 2) ∧ l true < l false ∧ r false < r true
~~~

所读回译　用小于二的格号表示在架上。两本书可以有两种摆法，每本书在不在架上，两次答案都相同。第一种摆法甲在乙前，第二种乙在甲前。

T04-069　一致　每本书的格号是否小于二在两次摆放中等值，两组严格不等式又把甲乙的先后顺序颠倒。

T12-053　一致　每本书两次格号是否小于二保持等值，但两次对书的格号作严格比较时方向相反，正对应先后颠倒。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Arrangement Book : Type} (has : Arrangement → Book → Prop) (library arranged : Arrangement → Prop), (∀ a, library a → arranged a) → ∀ (x y : Arrangement), (∀ b, has x b ↔ has y b) → library x → ¬ arranged y → (¬ library y ∧ ¬ ∃ f : (Book → Prop) → Prop, ∀ a, library a ↔ f (has a))
~~~

现行回译　设书保持某种空间关系是构成图书馆的必要条件。两处有完全相同的书，若第一处构成图书馆而第二处缺了这种关系，第二处便不构成图书馆。单凭有哪些书，也就无法判定这件事。

**[Read.Wittgenstein.signal](systems/parallel/Wittgenstein.md#signal)**

~~~text
∃ symptom target : Bool → Bool, symptom true = symptom false ∧ target true ≠ target false ∧ ¬ ∃ test : Bool → Bool → Prop, ∀ w s, test (symptom w) s ↔ s = target w
~~~

所读回译　两次所记录的表现相同，所等的信号不同，便没有只看这种表现就能对每个信号判定是否所等的办法。

T04-054　一致　两次表现相同而目标不同。对同一个候选信号，只输入表现和该信号的检验无法在两次都判准它是否为目标。

T08-028　一致　两次表现相同而目标不同，拿其中一个目标去检验会要求同一输入得出相反判断。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E F D U : Type} (expected : E → D) (trueOf : F → D → Prop) (expresses : U → E → Prop) (indicates : U → D), (∀ u e, expresses u e → indicates u = expected e) → ((∀ u e f, expresses u e → (Fits expected trueOf e f ↔ trueOf f (indicates u))) ∧ (∀ u v e e', expresses u e → expresses v e' → (expected e ≠ expected e' → indicates u ≠ indicates v) ∧ (indicates u = indicates v → ∀ f, Fits expected trueOf e f ↔ Fits expected trueOf e' f)))
~~~

现行回译　若一句话确在表达这次期待，所指明的就是这次所等的事。事实符合期待，也就是这句话所指明的情形在事实中成立。所等的事有别，表达所指也有别。两次表达所指相同，能满足一次期待的事实也能满足另一次。

**[Read.Wittgenstein.sky](systems/parallel/Wittgenstein.md#sky)**

~~~text
∃ rank seen : Paint → Nat, rank Paint.blue < rank Paint.white ∧ seen Paint.white < seen Paint.blue ∧ ¬ ∃ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) ∧ (∀ c, seen c = f (rank c))
~~~

所读回译　可有两套亮度次序，一套白比蓝亮，另一套蓝比白亮。没有一条保序的数值换算能从第一套得到第二套中每个颜色的亮度。

T06-029　一致　白蓝在两套数值中的严格次序互逆，任何非降函数都不能把第一套逐色换算成第二套。

T07-019　一致　第一套蓝低于白，第二套白低于蓝。任何弱保序换算都不能在白、蓝这两点同时给出第二套数值。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Object Colour : Type} (brighter : Object → Object → Prop) (lighter : Colour → Colour → Prop) (colour : Object → Colour), (∀ x y, brighter x y → ¬ brighter y x) → (∀ x y, lighter x y → ¬ lighter y x) → ∀ (heaven paper : Object), brighter heaven paper → ∀ (blue white : Colour), blue ≠ white → colour heaven = blue → colour paper = white → (∀ c, c ≠ white → lighter white c) → (brighter heaven paper ∧ ¬ lighter (colour heaven) (colour paper)) ∧ (lighter (colour paper) (colour heaven) ∧ ¬ brighter paper heaven)
~~~

现行回译　画里的天是蓝的，纸是白的，天比纸亮。若在调色板上白色比其余各色都亮，白便比蓝亮。每种比较里的「较亮」各有方向，不能倒过来也成立，因此画中纸没有比天亮，蓝色也没有比白色亮。

**[Read.Wittgenstein.slabs](systems/parallel/Wittgenstein.md#slabs)**

~~~text
∀ {X : Type} (k : Nat) (xs : List X), (∃ ys, pack k xs = some ys ∧ ys.length = k) ↔ k ≤ xs.length
~~~

所读回译　按次取用余下库存的第一块时，恰能取足所报数量，当且仅当库存长度够。

T06-039　一致　逐次取表头的操作须成功返回长度恰为所报数量的列表，这与原库存长度至少为该数互推。

T12-058　一致　取用规则逐次移去首件，成功还要求所得列表恰有 k 件。这与库存长度至少为 k 互为充要条件。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Stone : Type} (slab : Stone → Prop) (n : Nat) (items : List Stone), CountOut slab n items → items.length = n ∧ (∀ s, s ∈ items → slab s) ∧ (∀ k, (SayAndTake k items).map Prod.fst = Numerals k n ∧ (SayAndTake k items).map Prod.snd = items ∧ NoDoubleCount (SayAndTake k items)) ∧ (n = 5 → (SayAndTake 1 items).map Prod.fst = [1,2,3,4,5])
~~~

现行回译　照每步另取一块板的办法点出 n 块，清单就有 n 项，每项都是板。按这份清单给每一项配上从指定起点接着说的数词，读出的是连续 n 个数，取物的次序也完整保留，同一块板不会配上两个不同的数词。五块从一数起正是一、二、三、四、五。

**[Read.Wittgenstein.sleeping](systems/parallel/Wittgenstein.md#sleeping)**

~~~text
∃ wet says reports : Bool → Prop, (∀ w, wet w ↔ says w) ∧ wet true ∧ wet false ∧ reports true ∧ ¬ reports false ∧ ¬ ∃ judge : Prop → Prop → Prop, ∀ w, judge (wet w) (says w) ↔ reports w
~~~

所读回译　两次都下雨也都发出了那句话，只把一次算作报告。存在这样的解释，使任何仅凭是否下雨和有无发声的检验都不能恢复报告之别。

T01-099　一致　两次都下雨且发声与下雨逐次等值，两输入完全相同，报告判断却有真假之分，故不能只据两输入判定。

T07-029　一致　两场的雨与发声都为真，报告的真假却不同，所以以这两个命题为输入的同一判据无法重现差别。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {S : Type} (dream wet : S → Prop) (says claims right : S → DreamWords → Prop), (∀ s w, right s w → claims s w) → (∀ s w, dream s → says s w → ¬ claims s w) → ∀ (d r : S), (dream d ∧ says d .dreaming) → (dream r ∧ says r .raining ∧ wet r) → (TrueHere dream wet d .dreaming ∧ ¬ right d .dreaming) ∧ (TrueHere dream wet r .raining ∧ ¬ right r .raining)
~~~

现行回译　把「说对」理解为得先确有相应的断言。就梦中所说的这两句话，若梦话尚不构成这种断言，则说「我在做梦」时确在梦中，说「下雨」时也确有雨，两次都合于实情，两次都还谈不上说对。

**[Read.Wittgenstein.squares](systems/parallel/Wittgenstein.md#squares)**

~~~text
(List.range 3).map (fun r => (List.range 3).map (grid r)) = [[some Tile.R,some Tile.R,some Tile.S],[some Tile.G,some Tile.G,some Tile.G],[some Tile.R,some Tile.W,some Tile.W]] ∧ grid 0 1 ≠ grid 1 0
~~~

所读回译　从零起编号，三行依次读得红红黑、绿绿绿、红白白。第 0 行第 1 格为红，第 1 行第 0 格为绿，两格不同。

T02-031　一致　三行编码分别为 RRS、GGG、RWW，零起算的两处互换行列后分别是 R 和 G，确实不同。

T07-073　一致　按行号乘三加列号取格，三行依次为 RRS、GGG、RWW。互换零和一所得的两个格位分别为红与绿。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
ColourRows.join = Code ∧ Code.length = 9 ∧ Code.eraseDups = [Tile.R,Tile.S,Tile.G,Tile.W] ∧ Code.eraseDups.length = 4 ∧ (∀ t : Tile, t ∈ Code)
~~~

现行回译　依次连起三行，正得 RRSGGGRWW，共九个字母。每类只保留第一次出现，留下 R、S、G、W 四种。约定的四种字母在此句全都出现。

**[Read.Wittgenstein.twice](systems/parallel/Wittgenstein.md#twice)**

~~~text
∀ m : Nat, 0 < m → (∀ t, (hasDegree m t ∧ hasDegree m t) ↔ hasDegree m t) ∧ (∃ t, hasDegree (2*m) t ∧ ¬ (hasDegree m t ∧ hasDegree m t)) ∧ (∃ t, hasDegree m t ∧ hasDegree m t ∧ ¬ hasDegree (2*m) t)
~~~

所读回译　正的整级读数上，合取同一等级条件两次只得原条件。二倍等级和这份合取各有成立而另一方不成立的场合。

T03-021　一致　读数等于 m 两次与一次等价。取正数 m 和 2m 作读数，分别见证合取与二倍等级可以彼此分离。

T07-095　一致　同一等级条件重复合取逐点等于自身。正数 m 与 2m 有别，分别取这两个读数就得到两个方向的反例。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {E : Type} (one two first second : E → Prop), (∀ e, two e → ¬ one e) → (∃ e, two e) → ((∀ e, (one e ∧ one e) ↔ one e) ∧ ¬ (∀ e, two e ↔ one e ∧ one e) ∧ ((∀ e, two e ↔ first e ∧ second e) → (∀ e, one e → first e ∨ second e) → ∀ e, one e → (first e ∧ ¬ second e) ∨ (second e ∧ ¬ first e)))
~~~

现行回译　若确有亮度为两个单位的情形，且此时不能恰为一个单位，则把一单位的断言同自身合取只得到原断言，无法表示两单位。若两单位改由 b′ 和 b″ 同在来表示，一单位时又须有其中之一，就得分成只有前者和只有后者两种情形。

**[Read.Wittgenstein.unfinished](systems/parallel/Wittgenstein.md#unfinished)**

~~~text
∃ A : Nat → Nat → Bool, (∀ r, evade A ≠ A r) ∧ ∀ n, ∃ j, n ≤ j ∧ ∀ k, k < n → evade A k = A j k
~~~

所读回译　有一张表，对角改写的列不同于任何一行。每次只读有限开头，总还有一行前面这几位全同。

T01-011　一致　匹配前 n 位的行号必不小于 n，否则那行的对角位就在前缀内，必与改写值相反。

T08-066　一致　对角取反使每行都在自身行号处失配。因此匹配前 n 位的行号必至少为 n，且公式保证总有这样的行。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ (rows : Nat → Nat → Digit) (out : Nat → Digit), (∀ i, Change (rows i i) (out i)) → ∀ (needs : Nat → Nat), (∀ i, i < needs i) → (∀ k, ∃ n, ∀ i, i ≤ k → Reached needs rows out n i) ∧ (∀ n, ∃ i, i ≤ n ∧ ¬ Reached needs rows out n i) ∧ (∀ i, out ≠ rows i)
~~~

现行回译　设每个对角位都有一个须等到的较后位置。任取开头有限多行，总有一步能把这些行的差别全部核出。可是任取算到的一步，当时已经排到的行中又有一行仍未到核对的时候。依给出的改位规则，新列仍和每一行有别。

**[Read.Wittgenstein.visible](systems/parallel/Wittgenstein.md#visible)**

~~~text
∀ {X Y : Type} (write : X → Y) (read : Y → X), (∀ x, read (write x) = x) → ∀ x z, write x = write z → x = z
~~~

所读回译　若依新写法都能照原样复得，两份不同的推演不会被写成同一份新稿。

T03-014　一致　同一新稿经同一读法只能复得一个原稿，故能逐一还原就保证不同推演有不同写法。

T11-068　一致　新写法相同，读回后也相同。读回恰好复原，故原推演相同，逆否即不同推演不会合并。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Page Form Notation : Type} (essential : Page → Form) (record : Page → Notation) (replay : Notation → Page), (∀ p, essential (replay (record p)) = essential p) → (∀ p q, essential p = essential q → record p = record q) → ((∀ p q, record p = record q ↔ essential p = essential q) ∧ (∀ n p, essential (CopyAgain (fun q => replay (record q)) n p) = essential p))
~~~

现行回译　若依记录重写能还原证明的要点，具备相同要点的原稿又得到同一记录，那么两份记录相同恰在两稿要点相同时。按这个办法反复记录、重写任意有限次，要点不变。

**[Read.Wittgenstein.wood](systems/parallel/Wittgenstein.md#wood)**

~~~text
∀ w h : Nat, 0 < w → 1 < h → w * h = (w * h) * 1 ∧ w < w * h
~~~

所读回译　正底面积、高度超过一的整齐柴堆铺成一层，体积未变，所占面积却更大。

T05-077　一致　铺成高一层后的底面积为原底面积乘原高，体积等式照旧，正底面积与高度条件保证严格变大。

T10-005　一致　铺开后的底面积为原来的 w 乘 h，高为一，体积乘一不变。底为正且 h 大于一使面积严格增加。

以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为

~~~text
∀ {Stack Log : Type} (contains : Stack → Log → Prop) (wider dearer : Stack → Stack → Prop), (∀ x y, wider x y → dearer x y) → (∀ x y, dearer x y → ¬ dearer y x) → ∀ (before after : Stack), (∀ l, contains before l ↔ contains after l) → wider after before → (dearer after before ∧ ¬ dearer before after ∧ ¬ ∃ more : (Log → Prop) → (Log → Prop) → Prop, ∀ x y, dearer x y ↔ more (contains x) (contains y))
~~~

现行回译　若占地较广就较贵，较贵的一方不可能同时较便宜，把同一批柴摊得更开便要多付。前后较贵的次序不能倒过来。若只按两堆各有哪些柴来排价钱高低，两次输入相同，无法得到这个次序。

### 改动公式的检验题

列出 0 项。改式始终同当时的回译配对，保留原判。
