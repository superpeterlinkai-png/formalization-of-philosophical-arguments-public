# 莱布尼茨　逐条核读

[著述与体系](../../systems/Leibniz.md) · [总目](../README.md) · [数据](../readings/19-Leibniz.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 亚历山大的王位和他的战绩

[《形而上学谈》§VIII，Lestienne 版（1907），第 36 页](<https://fr.wikisource.org/wiki/Discours_de_m%C3%A9taphysique>)

> la qualité de Roy

把「国王」这一资格单独拿出来，靠它还读不出亚历山大会战胜大流士和波罗斯。莱布尼茨说上帝见到亚历山大的个体概念时，也见到可真实地述说他的各谓词的根据。

### LBN-001

推论　[`alexanderAndKing`](../../chapters/Leibniz.lean#L10) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-001)

若亚历山大的完整概念包含一切真实述说他的谓词，而至少有一个真实述说他的谓词不在王者概念中，那么至少有一个谓词属于他的完整概念而不属于王者概念，两个概念有别。

~~~text
∀ (P : 𝒰) (trueOf complete royal : P → Prop), (∀ p, trueOf(p) ⟶ complete(p)) ⟶ (∃ p, trueOf(p) ∧ ¬ royal(p)) ⟶ (∃ p, complete(p) ∧ ¬ royal(p)) ∧ complete ≠ royal
~~~

**范围**　以谓词范围表示概念，须先给出关于王者资格的那项缺失。这里未说明怎样从完整概念推演出战果。

## 恺撒决定渡过卢比孔河

[《形而上学谈》§XIII，Lestienne 版，第 43–45 页](<https://fr.wikisource.org/wiki/Discours_de_m%C3%A9taphysique>)

> contingente, quoyqu’elle soit certaine

莱布尼茨举恺撒决定渡河而不停下的例子，随后谈到依赖自由决定的真理何以确实而仍然偶然。把所选秩序下恺撒的决定写成条件句，便能查明相反事例须怎样改变条件。

### LBN-002

推论　[`rubiconConditional`](../../chapters/Leibniz.lean#L20) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-002)

若现实服从所选秩序，而凡依此秩序的情形恺撒都决定渡河，则现实中他作了这个决定。有他未作此决定的可能情形，当且仅当有这种情形落在该秩序之外。

~~~text
∀ (W : 𝒰) (D P : W → Prop) (a : W), D(a) ⟶ (∀ w, D(w) ⟶ P(w)) ⟶ P(a) ∧ ((∃ w, ¬ P(w)) ↔ ∃ w, ¬ D(w) ∧ ¬ P(w))
~~~

**范围**　未决定渡河也容许尚未决断。要说相反情形确有可能，还要用到原节关于相反者无矛盾的说明。

## 两次提升的效果

[《形而上学谈》§XVII，Lestienne 版，第 54–56 页](<https://fr.wikisource.org/wiki/Discours_de_m%C3%A9taphysique>)

> la force de ces deux corps est egale

举一磅到四法寻高和举四磅到一法寻高，按莱布尼茨采用的提升效果来衡量，所需的力相等。让它们分别从这些高度落下，比较速度与重量的乘积。

### LBN-003

例证　[`equalLiftUnequalMotion`](../../chapters/Leibniz.lean#L31) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-003)

两组重量乘高度为 1×4 和 4×1，相等。依速度比二比一算运动量，1×2 和 4×1 不等。

~~~text
(1 * 4 : ℕ) = 4 * 1 ∧ (1 * 2 : ℕ) ≠ 4 * 1
~~~

**范围**　两道算式检验同一对物体。速度比、落下后能复升至原高以及按提升效果量力的条件都从原例取来。

## 各循自身原则而相应

[《自然及实体间交通的新体系》§§14–15，Janet 版第一卷，第 641–642 页](<https://fr.wikisource.org/wiki/Syst%C3%A8me_nouveau_de_la_nature>)

> son propre fonds

灵魂中发生的事从它自身生出，却与外物相应。用两条各有变化法则的历程表示这一构想时，必须交代为什么起初的对应会延续。

### LBN-004

推论　[`concordantPaths`](../../chapters/Leibniz.lean#L37) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-004)

若两列状态各依自己的规则前进，起点相应，且任一相应对各进一格后仍相应，则每一步两列都相应。

~~~text
∀ (A B : 𝒰) (x : ℕ → A) (y : ℕ → B) (f : A → A) (g : B → B) (R : A → B → Prop), (∀ n, x(n+1) = f(x(n))) ⟶ (∀ n, y(n+1) = g(y(n))) ⟶ R(x(0),y(0)) ⟶ (∀ a b, R(a,b) ⟶ R(f(a),g(b))) ⟶ ∀ n, R(x(n),y(n))
~~~

**范围**　归纳用的是规则之间已经具有的配合。时间按自然数分步，规则如何获得这种配合仍属体系的创设问题。

## 无穷传抄的《几何原本》

[《论事物的根本起源》首段，Janet 版第一卷，第 659 页](<https://la.wikisource.org/wiki/De_rerum_orginatione_radicali>)

> semper alium ex alio descriptum

眼前这册可以由它所依据的前一册来说明。莱布尼茨把回溯一直推向过去，继而问何以从来就有这样的书、写的是这些内容。用越大的编号标越早的本子，可以把内容另换一套试算。

### LBN-005

例证　[`earlierCopies`](../../chapters/Leibniz.lean#L52) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-005)

按自然数给抄本编号，每册都有编号恰好大一的前本，没有一个编号能给全部编号作上界。任取两篇不同的文字，都能把它们分别放在两列的零号册上，使每列的每一册都与它的前本文字相同，而两列的同号册处处文异。

~~~text
(∀ n : ℕ, ∃ k : ℕ, k = n+1 ∧ n < k) ∧ ¬ (∃ k : ℕ, ∀ n : ℕ, n ≤ k) ∧ (∀ (C : 𝒰) (a b : C), a ≠ b ⟶ ∃ f g : ℕ → C, f(0) = a ∧ g(0) = b ∧ ∀ n, f(n) = f(n+1) ∧ g(n) = g(n+1) ∧ f(n) ≠ g(n))
~~~

**范围**　两列都取恒定内容。逐册忠实这条规则容许多种传抄史，书册和文字的存在在构造中已经给定。

## 经验例证的范围

[《人类理智新论》序言，Janet 版第一卷，第 15–16 页](<https://fr.wikisource.org/wiki/%C5%92uvres_philosophiques_de_Leibniz,_Alcan,_1900/Nouveaux_essais_sur_l%E2%80%99entendement_humain/Pr%C3%A9face>)

> les sens ne donnent jamais que des exemples

感官给出个别事实。莱布尼茨由历次例证转到普遍且必然的真理，这里先考察其中的全称推论，允许从任意性质来检验已有例证。

### LBN-006

校读　[`examplesAndCoverage`](../../chapters/Leibniz.lean#L64) · [`unobservedNext`](../../chapters/Leibniz.lean#L73) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-006)

凡已见各例都具有的性质，无论取什么性质，都能推及整个论域，当且仅当论域中的每一项都已经见过。

~~~text
∀ (A : 𝒰) (seen : A → Prop), (∀ P : A → Prop, (∀ x, seen(x) ⟶ P(x)) ⟶ ∀ x, P(x)) ↔ (∀ x, seen(x))
~~~

**范围**　正向证明取「已见」本身作性质。辅助证明另取自然数编号，对任意 n，性质「编号小于 n」在前 n 例都成立，在下一例就失效。即使遍历一个论域，也还有必然性需要说明。

## 病后失忆和他人证言

[《人类理智新论》II.xxvii，第二处 §9，德奥菲勒答语，Janet 版第一卷，第 195–196 页](<https://fr.wikisource.org/wiki/%C5%92uvres_philosophiques_de_Leibniz,_Alcan,_1900/Nouveaux_essais_sur_l%E2%80%99entendement_humain/Livre_second>)

> le témoignage des autres

疾病造成的记忆空白，可以由旁人的证言补上。德奥菲勒还谈到在一段后来因病忘掉的时间里故意做过的事可能招致惩罚。要凭这类连接认定归属，就得分辨证言是否可靠。

### LBN-007

推论　[`memoryWithTestimony`](../../chapters/Leibniz.lean#L83) · [`mistakenTestimony`](../../chapters/Leibniz.lean#L93) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-007)

若回忆与采纳的证言各自只连接同属一人的阶段，则不论怎样把这两种联系接成有限的链，包括只有一个阶段的零步链，链的两端都属于同一人。

~~~text
∀ (S A : 𝒰) (R T : S → S → Prop) (owner : S → A), (∀ x y, R(x,y) ⟶ owner(x) = owner(y)) ⟶ (∀ x y, T(x,y) ⟶ owner(x) = owner(y)) ⟶ ∀ x z : S, Chain((λ i j ↦ R(i,j) ∨ T(i,j)),x,z) ⟶ owner(x) = owner(z)
~~~

**范围**　辅助构造允许错误的证言，只用一步就连上归属不同的两个阶段。鉴别证言和判定责任各需另外的理由。

## 可能世界中的最优者

[《神义论》第一部 §8，Janet 版第二卷，第 88 页](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier>)

> s’il n’y avait pas le meilleur

莱布尼茨以智慧所作的选择说明，若可能世界中没有最好的，上帝就一个也不会创造。他把各处、各个时间的一切存在者合计为一个世界。

### LBN-008

推论　[`choiceAndOptimum`](../../chapters/Leibniz.lean#L99) · [`reasonToPrefer`](../../chapters/Leibniz.lean#L110) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-008)

假定智慧使受造世界至少与任一可能世界同样好。那么若没有最好者，就没有世界受造。若有世界受造，就有一个受造的世界至少与所有可能世界同样好。

~~~text
∀ (W : 𝒰) (asGood : W ⟶ W ⟶ Prop) (made : W ⟶ Prop), (∀ w, made(w) ⟶ ∀ v, asGood(w,v)) ⟶ (¬ (∃ w, ∀ v, asGood(w,v)) ⟶ ¬ (∃ w, made(w))) ∧ ((∃ w, made(w)) ⟶ ∃ w, made(w) ∧ ∀ v, asGood(w,v))
~~~

**范围**　附证另据《单子论》§§53–55。若选取须有胜于其余选择的理由，并且在一切有关方面相等就没有偏取其一的理由，才能进一步说明最好者的唯一性。

## 军官坚守岗位

[《神义论》第一部 §24，Janet 版第二卷，第 98–99 页](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier>)

> un devoir indispensable

城里两名驻军士兵争执将要动武，值守要地的军官若赶去阻止，就得离开岗位。讨论容许他人作恶时，莱布尼茨要说明履行不可推卸的职责会怎样限制干预。

### LBN-009

推论　[`guardOnDuty`](../../chapters/Leibniz.lean#L122) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-009)

若有尽职的办法，尽职必留守，进城干预必离岗，则进城干预都会失职，且至少有一种尽职的办法不进城干预。

~~~text
∀ (A : 𝒰) (D S I : A → Prop), (∃ a, D(a)) ⟶ (∀ a, D(a) ⟶ S(a)) ⟶ (∀ a, I(a) ⟶ ¬ S(a)) ⟶ (∀ a, I(a) ⟶ ¬ D(a)) ∧ (∃ a, D(a) ∧ ¬ I(a))
~~~

**范围**　存在前提保证真有可行的履职选择。争执后来怎样收场、是否另有旁人劝止，都不由这三条条件决定。

## 自由行动所据的理由

[《神义论》第三部 §288，Janet 版第二卷，第 273–274 页](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier>)

> l’incline sans la nécessiter

所认识到的善使意志有所倾向。莱布尼茨在这一节把理解、自发和相反者仍属可能合在一起说。形式重构把规定实际行动的条件列出来，以便追踪相反者所在的秩序。

### LBN-010

推论　[`freedomAndOrder`](../../chapters/Leibniz.lean#L132) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-010)

设行动者有理解和自发性，决定行动的条件在现实中具备，且凡具备这套条件的情形都发生这一行动。若还有不发生这一行动的可能情形，那么行动在现实中发生，理解、自发性和相反者的可能性同时具备，且有一种情形既缺少这套决定条件，也没有发生这一行动。

~~~text
∀ (W : 𝒰) (I S : Prop) (D A : W → Prop) (w : W), I ⟶ S ⟶ D(w) ⟶ (∀ u, D(u) ⟶ A(u)) ⟶ (∃ u, ¬ A(u)) ⟶ A(w) ∧ (I ∧ S ∧ ∃ u, ¬ A(u)) ∧ (∃ u, ¬ D(u) ∧ ¬ A(u))
~~~

**范围**　对相反情形的定位只用决定条件和相反者的见证。理解和自发性各由前提供给，证明未分析它们怎样影响选择。

## 单子之间的内在差别

[《单子论》§§8–9，Janet 版第一卷，第 708 页](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>)

> une différence interne

第 8 节从单子须有质说起，第 9 节要求任意两个单子彼此有别，且差别可落实在内在规定上。下面两向都读第 9 节的内在规定。

### LBN-011

概念与条件　[`internalDiscernment`](../../chapters/Leibniz.lean#L140) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-011)

任意两个不同对象至少有一项内在规定不同，当且仅当在所有所列规定上都相同的对象就是同一个。

~~~text
∀ (A P : 𝒰) (F : P → A → Prop), (∀ x y, x ≠ y ⟶ ∃ p, ¬ (F(p,x) ↔ F(p,y))) ↔ (∀ x y, (∀ p, F(p,x) ↔ F(p,y)) ⟶ x = y)
~~~

**范围**　两向用经典反证。若所列规定不全，结论的适用范围也随之变化，尤其不能把一时未辨出差别当成全同。

## 走进放大的磨坊

[《单子论》§17，Janet 版第一卷，第 709 页](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>)

> comme dans un moulin

按比例放大一架能知觉的机器，走进去察看，所遇尽是相互推动的零件。把这一考察写成推理时，须说明机械解释一旦成立，何以必能在察看中找到解释知觉的东西。

### LBN-012

校读　[`millTest`](../../chapters/Leibniz.lean#L156) · [`millWithoutLocalization`](../../chapters/Leibniz.lean#L166) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-012)

若机械说明一旦成立，就能在所察之物中找到某项解释知觉，而所察各项都解释不了知觉，那么机械说明不成立。若再假定解释知觉的途径只有机械说明或诉诸简单实体，便须转向简单实体。

~~~text
∀ (P : 𝒰) (M S : Prop) (explains : P → Prop), (M ⟶ ∃ p, explains(p)) ⟶ (∀ p, ¬ explains(p)) ⟶ ¬ M ∧ ((S ∨ M) ⟶ S)
~~~

**范围**　辅助构造撤去能在所察之物中找到解释的要求。即使保留两种途径的析取，逐项察看都落空，仍可让机械说明成立，诉诸简单实体的一支不成立。

## 从醒来回溯

[《单子论》§§14、20–23，Janet 版第一卷，第 709–710 页](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>)

> d’une autre perception

从昏沉中醒转，重新觉察到知觉。莱布尼茨说按自然进程，一个知觉只能从另一个知觉而来，于是能往前追到并未觉察的阶段。

### LBN-013

推论　[`perceptionBeforeAwakening`](../../chapters/Leibniz.lean#L173) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-013)

若觉察必有知觉，且到醒来为止每一步的知觉都要求上一步有知觉，那么由醒时有觉察、起点无觉察，可知起点已有未被觉察的知觉。

~~~text
∀ (P A : ℕ → Prop) (n : ℕ), (∀ t, A(t) ⟶ P(t)) ⟶ (∀ t, t < n+1 ⟶ P(t+1) ⟶ P(t)) ⟶ A(n+1) ⟶ ¬ A(0) ⟶ P(0) ∧ ¬ A(0)
~~~

**范围**　起点选在无觉察的时段。有限步回推只保留知觉的存在，所知觉的内容和清晰度可以改变。

## 偶然事物系列以外的充分理由

[《据理而立的自然与恩典的原则》§§7–8，Janet 版第一卷，第 727 页](<https://fr.wikisource.org/wiki/Principes_de_la_nature_et_de_la_gr%C3%A2ce>)

> hors de cette suite des choses contingentes

若以先前的运动说明现在的运动，仍可继续追问前一运动的理由。第 8 节称必然者自身带有它存在的理由。下式的 R 专指还须向别处另求的理由。

### LBN-014

推论　[`beyondTheSeries`](../../chapters/Leibniz.lean#L190) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-014)

若有最终根据，每个偶然者都另有理由，而任何最终根据都没有进一步的理由，则有一个不属偶然系列的最终根据。对这同一个根据，若它一旦不是必然存在就另有理由，便可推出它必然存在。

~~~text
∀ (A : 𝒰) (G C N : A → Prop) (R : A → A → Prop), (∃ x, G(x)) ⟶ (∀ x, C(x) ⟶ ∃ y, R(y,x)) ⟶ (∀ x, G(x) ⟶ ¬ (∃ y, R(y,x))) ⟶ ∃ x, G(x) ∧ ¬ C(x) ∧ ((¬ N(x) ⟶ ∃ y, R(y,x)) ⟶ N(x))
~~~

**范围**　后一条件只须对所取的根据成立。最终根据的存在由前提给出，这段推理考察其性质。

## 把世界的东西方互换

[致克拉克第三文 §5，Janet 版第一卷，第 743 页，参克拉克第三答第 748 页](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_(F%C3%A9lix_Alcan)/5>)

> un échange de l’Orient et de l’Occident

设物体间的关系全都保留，只在所谓绝对空间里把东西对换。莱布尼茨认为没有理由使上帝独取一种安置。这里分列关系不变对理由的影响，以及要把两种安置算作有别时所需的理由。

### LBN-015

推论　[`reversalOfSpace`](../../chapters/Leibniz.lean#L199) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-015)

两种安置有相同的相对构形。若这使每条候选理由对二者同样适用，而二者有别又须有独适用于第一种的理由，则两种安置相同。

~~~text
∀ (W C K : 𝒰) (pos : W → C) (reason : K → W → Prop) (x y : W), pos(x) = pos(y) ⟶ (∀ k, pos(x) = pos(y) ⟶ (reason(k,x) ↔ reason(k,y))) ⟶ (x ≠ y ⟶ ∃ k, reason(k,x) ∧ ¬ reason(k,y)) ⟶ x = y
~~~

**范围**　关键在承认构形不变便保留每条理由的适用性。克拉克以意志可以成为理由来回应，分歧落在这个条件上。

## 把「理」解作规则

[《论中国哲学的信》第一节，§§IX、XII、XV，第 174–177 页](<https://fr.wikisource.org/wiki/Lettre_de_M._Leibniz_sur_la_philosophie_Chinoise/1>)

> la Raison ou la Règle

莱布尼茨依其所读的报告，把「理」解作理性或规则。第一质料可以接受种种形式，却缺少能动的本原。这里依照他所用的「完善性的来源」来检查这一辨析能支持哪些认同。

### LBN-016

校读　[`liAndMatter`](../../chapters/Leibniz.lean#L210) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-016)

若理是完善性的来源而第一质料无此属性，二者就不同。另可让零和一都有该属性、二没有，且零和一仍然有别。

~~~text
∀ (A : 𝒰) (S : A → Prop) (l m : A), ((S(l) ∧ ¬ S(m)) ⟶ l ≠ m) ∧ (∃ T : ℕ → Prop, T(0) ∧ T(1) ∧ ¬ T(2) ∧ (0 : ℕ) ≠ 1)
~~~

**范围**　数例只模拟理与上帝共有一个规定的情形。莱布尼茨对中文材料的取舍以及他进一步认同二者的根据还得另查。

## 回溯中所有物体合称为 C

[《论组合术》附《上帝存在的证明》，莱比锡，1666，A3 背面，第 5–7 项与步骤 14–19，扫描第 17 页](<https://archive.org/details/ita-bnc-mag-00000844-001/page/n16/mode/1up>)

> comprehendimus in C.

若发动者仍是物体，便继续问它由什么推动。无穷回溯这一支把诸物体合称 C，从各部分都动说到 C 动，再为 C 求一个有别于 C 的发动者。此处「有别」的范围决定了第 18 步能否过渡到非物体。

### LBN-017

推论　[`movingWhole`](../../chapters/Leibniz.lean#L220) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-017)

若 C 的各部分都运动，各部分运动足以使整体运动，且凡运动者都有异于它的推动者，便可知 C 运动，并有异于它的推动者。再假定凡推动 C 的物体或为 C 自身、或为它的部分，而 C 的推动者都不是它的部分，才可推出有一个非物体的推动者。

~~~text
∀ (A : 𝒰) (body moving part : A ⟶ Prop) (moves : A ⟶ A ⟶ Prop) (c : A), (∀ x, part(x) ⟶ moving(x)) ⟶ ((∀ x, part(x) ⟶ moving(x)) ⟶ moving(c)) ⟶ (∀ y, moving(y) ⟶ ∃ x, moves(x,y) ∧ x ≠ y) ⟶ moving(c) ∧ (∃ x, moves(x,c) ∧ x ≠ c) ∧ ((∀ x, moves(x,c) ⟶ body(x) ⟶ x = c ∨ part(x)) ⟶ (∀ x, moves(x,c) ⟶ ¬ part(x)) ⟶ ∃ x, moves(x,c) ∧ ¬ body(x))
~~~

**范围**　第 16 步原印作 per 6。由部分运动推出整体运动见第 7 项公理三。第 18 步所说的回溯范围和“异于”的含义分作两个条件。第 19 步另用无限力量的定义。

## 辨认红色和说出标志

[《关于认识、真理和观念的沉思》（1684），Janet 版第一卷，第 621–622 页](<https://la.wikisource.org/wiki/Meditationes_de_cognitione%2C_veritate_et_ideis>)

> non vero notis enuntiabilibus

颜色、气味、滋味都能凭感官辨认，然而难以向从未见过红色者说出它的辨别标志。把可说出的标志单列出来，能检查清楚的认识怎样仍然混杂。

### LBN-018

推论　[`discriminatingMarks`](../../chapters/Leibniz.lean#L236) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-018)

给定能认出某物，且对每一别物都能找到一项本物具备、对方缺少的标志。若还有某一别物具备本物所有能说出的标志，则虽已认出本物，它仍有说不出的标志，也无法单凭可说的标志逐个排除全部别物。

~~~text
∀ (X K : 𝒰) (has : K → X → Prop) (say : K → Prop) (x : X) (recognize : X → Prop), recognize(x) ⟶ (∀ y, y ≠ x ⟶ ∃ k, has(k,x) ∧ ¬ has(k,y)) ⟶ (∃ y, y ≠ x ∧ ∀ k, say(k) ⟶ has(k,x) ⟶ has(k,y)) ⟶ recognize(x) ∧ (∃ k, has(k,x) ∧ ¬ say(k)) ∧ ¬ (∀ y, y ≠ x ⟶ ∃ k, say(k) ∧ has(k,x) ∧ ¬ has(k,y))
~~~

**范围**　用来分辨的标志可以因对象而异。证明取那个共享全部可述标志的别物，才找得到一项不能说出的差别。

## 复合物所含的简单者

[《单子论》§§1–3，Janet 版第一卷，第 707 页](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>)

> aggregatum des simples

莱布尼茨开头把复合物说成简单者的聚合，随即由简单者没有部分说到它没有广延、形状且不可分。取其中关于广延的一步，须把广延与有部分的联系写出来。

### LBN-019

推论　[`constituent`](../../chapters/Leibniz.lean#L251) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-019)

若有复合物，各复合物都含简单成分，简单者无真部分，而有广延者都有真部分，则某个复合物含有无广延的简单成分。

~~~text
∀ (A : 𝒰) (composite simple extended : A → Prop) (part : A → A → Prop), (∃ x, composite(x)) ⟶ (∀ x, composite(x) ⟶ ∃ y, simple(y) ∧ part(y,x)) ⟶ (∀ y, simple(y) ⟶ ¬ ∃ z, part(z,y)) ⟶ (∀ y, extended(y) ⟶ ∃ z, part(z,y)) ⟶ ∃ x y, composite(x) ∧ part(y,x) ∧ simple(y) ∧ ¬ extended(y)
~~~

**范围**　简单成分的存在由「聚合」的读法带入。反证进一步排除这一成分有广延。

## 受造单子的自然变化

[《单子论》§§7、10–11，合读 §§1–3，Janet 版第一卷，第 707–708 页](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>)

> un principe interne

受造单子不断变化，外因却无法进入单子内部发生作用。莱布尼茨由此谈自然变化的内在原则。把这段连到开头的聚合说，就要追踪同一简单者怎样同时符合两段的规定。

### LBN-020

推论　[`sourceOfChange`](../../chapters/Leibniz.lean#L263) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-020)

在受造物中，若每个简单者都经历自然变化，每个经历自然变化的事物都有这种变化的根源，且外在于某个简单者的原则不能成为它的变化根源，那么每个简单者都经历自然变化，并在自身之内有这种变化的根源。

~~~text
∀ (A K : 𝒰) (S C : A → Prop) (origin inside : K → A → Prop), (∀ x, S(x) ⟶ C(x)) ⟶ (∀ x, C(x) ⟶ ∃ k, origin(k,x)) ⟶ (∀ x k, S(x) ⟶ ¬ inside(k,x) ⟶ ¬ origin(k,x)) ⟶ ∀ x, S(x) ⟶ C(x) ∧ ∃ k, origin(k,x) ∧ inside(k,x)
~~~

**范围**　外在按「不在这个简单者之内」理解，故以经典反证取得内在性。结论容许有多个这样的原则。

### LBN-021

推论　[`createdSimple`](../../chapters/Leibniz.lean#L276) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-021)

在受造物中，设有复合物，每个复合物都含简单成分，简单者没有真部分，而有广延者都有真部分。再设每个简单者都经历自然变化，凡经历这种变化的都有变化的根源，外在于一个简单者的原则又不能成为它的变化根源。那么某个复合物中有一个简单成分，它没有广延，却经历自然变化，并且在自身之内有这种变化的根源。

~~~text
∀ (A K : 𝒰) (B S X C : A → Prop) (P : A → A → Prop) (origin inside : K → A → Prop), (∃ x, B(x)) ⟶ (∀ x, B(x) ⟶ ∃ y, S(y) ∧ P(y,x)) ⟶ (∀ y, S(y) ⟶ ¬ ∃ z, P(z,y)) ⟶ (∀ y, X(y) ⟶ ∃ z, P(z,y)) ⟶ (∀ x, S(x) ⟶ C(x)) ⟶ (∀ x, C(x) ⟶ ∃ k, origin(k,x)) ⟶ (∀ x k, S(x) ⟶ ¬ inside(k,x) ⟶ ¬ origin(k,x)) ⟶ ∃ x y, B(x) ∧ P(y,x) ∧ S(y) ∧ ¬ X(y) ∧ C(y) ∧ ∃ k, origin(k,y) ∧ inside(k,y)
~~~

**范围**　两段证明用同一个成分。限制在受造物中，才能把受造单子的变化法则用于所取的简单者。

## 逐项给理由与整个系列的最后根据

[《单子论》§§32、36–38，Janet 版第一卷，第 712–713 页](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>)

> contingents antérieurs

对于这次书写，可以追溯握笔时的运动，也可以考察写作的目的。再分析这些细节，只会遇见另一些更早或更细的偶然之事。莱布尼茨继而为整个系列求最后的理由。

### LBN-022

例证　[`localReasons`](../../chapters/Leibniz.lean#L288) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-022)

可以在自然数上规定一种给出理由的关系，使每项都有一个更早的理由，且凡给出理由者的编号都比它所说明者大。在这个系列中，没有哪一项缺少进一步的理由。

~~~text
∃ R : ℕ → ℕ → Prop, (∀ x, ∃ y, R(y,x)) ∧ (∀ y x, R(y,x) ⟶ x < y) ∧ ¬ (∃ z, ¬ ∃ y, R(y,z))
~~~

**范围**　用传抄本的编号便可构造这种关系。这个例子只管逐项回溯，整个系列存在的理由需另行提出。

### LBN-023

推论　[`seriesAndNecessity`](../../chapters/Leibniz.lean#L302) · [分章原文与回译](../../../catalog/texts/Leibniz.md#lbn-023)

若至少有一个最后根据，每个偶然者都另有理由，而任何最后根据都没有进一步的理由，那么并非一切都属偶然。若再规定凡不必然者都属偶然，就有一个最后根据既不属偶然又是必然的。

~~~text
∀ (A : 𝒰) (G C N : A → Prop) (R : A → A → Prop), (∃ x, G(x)) ⟶ (∀ x, C(x) ⟶ ∃ y, R(y,x)) ⟶ (∀ x, G(x) ⟶ ¬ (∃ y, R(y,x))) ⟶ ¬ (∀ x, C(x)) ∧ ((∀ x, ¬ N(x) ⟶ C(x)) ⟶ ∃ x, G(x) ∧ ¬ C(x) ∧ N(x))
~~~

**范围**　R 只表示还须另求的理由。附加的分类条件把「不必然」送回须另有理由的情形。此处未论证最后根据的唯一性。
