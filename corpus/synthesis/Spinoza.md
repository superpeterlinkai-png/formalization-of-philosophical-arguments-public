# 斯宾诺莎　从实体与自存的努力到共同的善、幸福与公民生活

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/Spinoza.md)　·　[完整证明](Spinoza.lean)
<!-- /generated -->

第一部规定实体在自身中并通过自身被理解，样态则在他物中并通过他物被理解。到了第二部，斯宾诺莎考虑心灵知觉到的这具身体，仍然要用这一规定。一件个别事物的观念所包含的东西，后来使他能说明，人人都可以享有同一个最高善。

第三部还从个别事物对神的能力的特定表现，说明它保持自身存在的努力。第四部把同一努力用在人身上，说明依理性而行时追求的是理解。至此第二部关于人人可有的认识便有了伦理上的意义。

第五部再次用到第一部的依存关系。由身体的变状可以想到神。心灵还能从对神的某些属性的充分观念进到对个别事物本质的认识。斯宾诺莎沿着后一条路说明从认识生出的喜悦、对神的理智之爱和这种爱在节制欲望中所起的作用。以下用第一部的两项规定贯穿这些推导。各部的其他命题和相互引据可查[《伦理学》五部](../../catalog/ETHICA.md)。

第一部命题 18 说明神是万物的内在因。《神学政治论》第六章从神的决定和自然的普遍法则说明奇迹之名的含义。第三部命题 6 又把个物对神的能力的表现带进政治论证。《神学政治论》第十六章援用各物力求保持自身状态的法则来说明自然权利。《政治论》把力量的尺度用在联合起来的众人身上。下文引《政治论》据 Émile Saisset 法译本。下文从《伦理学》的第三部再走一遍这条路，最后回到《神学政治论》所写的公民向国家提议废法的行动。这里依论证的联系安排次序。

<!-- generated -->
<details>
<summary>展开全篇推导图</summary>

```mermaid
flowchart TD
  s0["实体的本性包含存在"]
  s1["每一实体所具的属性也属于神"]
  s2["凡存在的都在神之中"]
  s3["神是万物的内在因"]
  s4["自然中发生的事与普遍法则"]
  s5["奇迹的名称和记述者能给出的解释"]
  s6["一个现实个物的观念包含神的本质"]
  s7["人的心灵对神的本质有充分认识"]
  s8["能毁灭一物者与它相反"]
  s9["个物以确定的方式表现神的能力"]
  s10["德性以保存自己的努力为基础"]
  s11["依自身本性的法则行动"]
  s12["理性所追求的是理解"]
  s13["心灵最高的善在于认识神"]
  s14["最高的善可以共同享有"]
  s15["追求德性的人也愿他人理解"]
  s16["身体的各种变状都可联系到神的观念"]
  s17["第三种认识带来伴有自知的喜悦"]
  s18["以神为原因的观念伴随这种喜悦"]
  s19["幸福在心灵的活动本身"]
  s20["享有这种爱时心灵对情感的能力"]
  s21["享有幸福增进节制欲望的能力"]
  s22["尽其所能保持自身"]
  s23["欲求在个体身上发生效力"]
  s24["合力所及的权利"]
  s25["以共同权利组织行动"]
  s26["许诺与威吓所能促成的事"]
  s27["判断能力的保留"]
  s28["表达所见并遵行法令"]
  s29["指出法律有违健全理性"]
  s0 --> s1
  s1 --> s2
  s1 --> s3
  s2 --> s3
  s3 --> s4
  s4 --> s5
  s2 --> s6
  s6 --> s7
  s8 --> s9
  s9 --> s10
  s11 --> s12
  s2 --> s13
  s7 --> s14
  s13 --> s14
  s12 --> s15
  s2 --> s16
  s13 --> s17
  s17 --> s18
  s18 --> s19
  s20 --> s21
  s9 --> s22
  s22 --> s23
  s24 --> s25
  s26 --> s27
  s28 --> s29
```

箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。

</details>
<!-- /generated -->

## 第一部　实体、属性和样态

### 实体的本性包含存在
<!-- step:necessarySubstance -->
[第一部命题 6 绎理的另一证明及命题 7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit113>)先排除实体由他物产生。若有这样的原因，按公理 4，认识效果就要涉及认识原因。实体应当通过自身被理解，因而不能依赖另一物来形成自己的概念。证明由此称实体为自因。这一步采用了自身和他因穷尽原因的读法。按定义 1，自因的本质包含存在。

以 S 表示实体，E 表示实存，B 表示本质包含存在，N 表示不能设想其不存在。[命题 11 的第一证](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit248>)用公理 7 排除可以设想神不存在的情形。这里把从 N 到 E 的落实也列出。下文用 I 记此处所用定义、公理及两项解释条件。

`I, S(x) ⊢ B(x) ∧ N(x) ∧ E(x)`

<!-- generated -->
用于 [每一实体所具的属性也属于神](#每一实体所具的属性也属于神)　·　[Lean](Spinoza.lean#L14)
<!-- /generated -->

### 每一实体所具的属性也属于神
<!-- step:onlySubstance -->
[命题 14](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375>)取神为绝对无限的实体 g。上一证明适用于任一实体。先对 g 用一次，得到神实存，再对给定的实体 x 用一次，得到 x 也实存。从 x 借以说明自身的属性中取出 a。依定义 6，凡表达实体本质的属性都不能从神那里排除。所以 x 和 g 共有 a。这时用到[命题 5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)的结论，共有同一属性的两个实存实体不能相异。下式以 U 记这一限定下的命题 5。证明它时由属性差异转到共有一项属性的困难，见[分章证明与解释](../../catalog/texts/Spinoza.md#spn-005)。

`I, S(g), ∀x(S(x) → ∃a A(x,a)), ∀xa((S(x) ∧ A(x,a)) → A(g,a)), U ⊢ E(g) ∧ ∀x(S(x) → x = g)`

<!-- generated -->
取用 [实体的本性包含存在](#实体的本性包含存在)　·　用于 [凡存在的都在神之中](#凡存在的都在神之中)、[神是万物的内在因](#神是万物的内在因)　·　[Lean](Spinoza.lean#L20)
<!-- /generated -->

### 凡存在的都在神之中
<!-- step:inAndThrough -->
[命题 15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394>)把刚才的唯一性推到实体和样态两种情形。若 x 是实体，依定义 3，它在自身中并通过自身被理解，再将 x 换成 g。若 x 是样态，依定义 5 和此处的证明，取它所依存的实体 y，前一步给出 y = g。写 In 表示在其中，Through 表示通过它被理解，C 表示可以被理解。合写两种情形时，采用对已给出或可被理解的事物都适用的分类。以下用 L 记右式。

`∀x(S(x) → x = g), 定义 3、5 及公理 1 的分类 ⊢ ∀x((E(x) ∨ C(x)) → In(x,g) ∧ Through(x,g))`

<!-- generated -->
取用 [每一实体所具的属性也属于神](#每一实体所具的属性也属于神)　·　用于 [神是万物的内在因](#神是万物的内在因)、[一个现实个物的观念包含神的本质](#一个现实个物的观念包含神的本质)、[心灵最高的善在于认识神](#心灵最高的善在于认识神)、[身体的各种变状都可联系到神的观念](#身体的各种变状都可联系到神的观念)　·　[Lean](Spinoza.lean#L29)
<!-- /generated -->

### 神是万物的内在因
<!-- step:immanentCause -->

[命题 18 的证明](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit665>)把刚才两步合在一起。命题 15 给出一切实有之物都在神之中。再用[命题 16 绎理一](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542>)，神是这些东西的动力因。又据命题 14，神以外无别的实体能在自身中存在。用 J(x,g) 记 x 在神之中，C(g,x) 记神是 x 的原因。式中列出证明用来说明内在因的两项内容。命题 16 关于由神的本性以无限多方式推出无限多事物的论证在此取其绎理。

`∀x(E(x) → J(x,g)), ∀x(E(x) ∧ J(x,g) → C(g,x)), ∀x(S(x) → x=g) ⊢ ∀x(E(x) → J(x,g) ∧ C(g,x)) ∧ ¬∃x(S(x) ∧ x≠g)`

<!-- generated -->
取用 [每一实体所具的属性也属于神](#每一实体所具的属性也属于神)、[凡存在的都在神之中](#凡存在的都在神之中)　·　用于 [自然中发生的事与普遍法则](#自然中发生的事与普遍法则)　·　[Lean](Spinoza.lean#L41)
<!-- /generated -->

### 自然中发生的事与普遍法则
<!-- step:universalLaws -->

[《神学政治论》第六章](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VI#:~:text=leges%20naturae%20universales>)回用第四章关于神的理解与意志的说明，把自然的普遍法则称为从神的本性必然随出的决定。若一件事违背这样的法则，就也违背神的决定、理解和本性。承认神作出这件事，便须承认神违背自己的本性而行动，斯宾诺莎据此排除这种情形。

两书在神是实际发生之事的原因这一点上接合。这里用上一证明中的 C(g,x) 表示第六章所说的神产生这一效果，另取该章关于法则和神的本性的规定。l 遍及自然的普遍法则，D 为神的决定，B 为违背法则，A 为违背神的本性。

`∀x(E(x) → C(g,x)), ∀l D(l), ∀x l(D(l) ∧ B(x,l) → A(x)), ∀x(C(g,x) → ¬A(x)) ⊢ ∀x(E(x) → ∀l ¬B(x,l))`

<!-- generated -->
取用 [神是万物的内在因](#神是万物的内在因)　·　用于 [奇迹的名称和记述者能给出的解释](#奇迹的名称和记述者能给出的解释)　·　[Lean](Spinoza.lean#L60)
<!-- /generated -->

### 奇迹的名称和记述者能给出的解释
<!-- step:miracleReport -->

[同章对奇迹一名的解释](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VI#:~:text=nomen%20miraculi>)落在人的见解上。所说的事，我们或至少记述者无法援用另一件习见的事说明其自然原因。取后一层意思，M(r,x) 指 x 对记述者 r 而言是奇迹，F(r,x) 指 r 能这样说明 x。对于确曾发生的 x，上一结论仍逐条适用。第六章读《出埃及记》第十章时还从叙述本身指出，蝗虫入境有吹了一昼夜的东风，离境有强劲的西风。

`∀r x(M(r,x) → ¬F(r,x)), ∀x(E(x) → ∀l ¬B(x,l)) ⊢ ∀r x(E(x) ∧ M(r,x) → ¬F(r,x) ∧ ∀l ¬B(x,l))`

<!-- generated -->
取用 [自然中发生的事与普遍法则](#自然中发生的事与普遍法则)　·　[Lean](Spinoza.lean#L67)
<!-- /generated -->

## 第二部　个别事物的观念和人人可有的认识

### 一个现实个物的观念包含神的本质
<!-- step:ideaOfSingular -->
[第二部命题 45](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2771>)先用本部命题 8 绎理指出，现实个物 x 的观念 i 包含它的本质和存在。由 L 知，x 要通过神才可被理解。按第二部命题 6，须在 x 所属的那个属性下考虑作为原因的神。取这个属性 a，公理 4 把对原因的认识带进 i，于是 i 包含 a 的概念。属性所表达的正是神永恒无限的本质。O(i,x) 限于现实个物的观念，F(i,g) 表示 i 包含神的这一本质。

`L, IIp8 绎理, IIp6, Ia4, Id6 ⊢ ∀ix(O(i,x) → F(i,g))`

<!-- generated -->
取用 [凡存在的都在神之中](#凡存在的都在神之中)　·　用于 [人的心灵对神的本质有充分认识](#人的心灵对神的本质有充分认识)　·　[Lean](Spinoza.lean#L93)
<!-- /generated -->

### 人的心灵对神的本质有充分认识
<!-- step:knowledgeInEach -->
[命题 46](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2794>)回看命题 45 的证明。无论把一物当作部分或整体，同一证明都适用。由此所得的认识所据的东西为一切事物所共有，在部分和整体中同样具备。命题 38 遂给出这项认识的充分性。这里把从普遍适用到部分和整体中同样具备的推断连同命题 38 合作一条规则 Q。

[命题 47](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2806>)还调用关于身体变状及其观念的论证。每个心灵 h 都有藉以知觉自身、自己的身体和外物为实际存在的观念。取其中一个便足以使用 Q。K(h,g) 专指对神永恒无限的本质的充分认识。这只涉及该观念包含的这一项内容。

`∀ix(O(i,x) → F(i,g)), Q, ∀h∃ix(持有(h,i) ∧ O(i,x)) ⊢ ∀h K(h,g)`

<!-- generated -->
取用 [一个现实个物的观念包含神的本质](#一个现实个物的观念包含神的本质)　·　用于 [最高的善可以共同享有](#最高的善可以共同享有)　·　[Lean](Spinoza.lean#L106)
<!-- /generated -->

## 第三部　个别事物保持自身存在的努力

### 能毁灭一物者与它相反
<!-- step:incompatible -->

[第三部命题 4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3420>) 从一物的定义说起。定义肯定它的本质。只把注意力放在这件事物自身，就不能在其中找到取消它的东西。固定这件事物，用 E₀ 记本质得到肯定，D(d) 记 d 能毁灭它，I(d) 记 d 在它本身之内。[命题 5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3427>) 接着假定二者能同在一个主体内，记作 T(d)。原证明认为这就使同一主体内有了能毁灭它的东西。下式把这一步列为由 T 到 I 的条件。以 d 能够毁灭它的方面为限，两者不能共处。

`E₀，∀d [(I(d) ∧ D(d)) → ¬E₀]，∀d [T(d) → I(d)] ⊢ ∀d [D(d) → ¬I(d) ∧ ¬T(d)]`

<!-- generated -->
用于 [个物以确定的方式表现神的能力](#个物以确定的方式表现神的能力)　·　[Lean](Spinoza.lean#L127)
<!-- /generated -->

### 个物以确定的方式表现神的能力
<!-- step:perseverance -->

[命题 6](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3436>) 回用第一部命题 25 绎理和命题 34。个别事物以确定的方式表现神的属性，由此也表现神藉以存在和活动的能力，记作 P。斯宾诺莎接着用上一步说，这一事物反抗凡能取消它的存在者。用 O(d) 记这种反抗。从不能共处到反抗，式中保留了命题 6 对这份能力的用法。P 同这种反抗合起来，给出这里对「尽其自身之力努力保持存在」的表达，简记为 S₀。

`P，∀d [D(d) → ¬T(d)]，∀d [(P ∧ D(d) ∧ ¬T(d)) → O(d)] ⊢ P ∧ ∀d [D(d) → O(d)]`

<!-- generated -->
取用 [能毁灭一物者与它相反](#能毁灭一物者与它相反)　·　用于 [德性以保存自己的努力为基础](#德性以保存自己的努力为基础)、[尽其所能保持自身](#尽其所能保持自身)　·　[Lean](Spinoza.lean#L136)
<!-- /generated -->

## 第四部　从保存自身到努力理解

### 德性以保存自己的努力为基础
<!-- step:noEarlierVirtue -->

[第三部命题 7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3447>) 根据第一部命题 36 和 29 说，事物的本质必有结果，而事物所能做的也只及从其本性必然推出的事。于是它借以单独或同别的事物一道发生作用的能力，即上文所说的努力，就是它的现实本质。下面把命题 7 对这份努力的认定作为已给的关系，e 和 a 分别指努力与现实本质。

[第四部命题 22](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5995>) 把这项认定用于人。依本部定义 8，德性指人的本质就其有能力依自身本性的法则产生结果而言。v 遍历所提出的德性在这一规定下所指的能力。若能设想一种德性在 e 之前，便是把同一人的本质设想在它自身之前。用 ≺ 表示这种先在关系。绎理再用命题 21 所说的离不开自身存在，把这种努力称作德性最初和唯一的基础。

`S₀，S₀ → e = a，∀v [V(v) → v = a]，¬(a ≺ a) ⊢ e = a ∧ ¬∃v [V(v) ∧ v ≺ e]`

<!-- generated -->
取用 [个物以确定的方式表现神的能力](#个物以确定的方式表现神的能力)　·　[Lean](Spinoza.lean#L140)
<!-- /generated -->

### 依自身本性的法则行动
<!-- step:byReason -->

[第四部命题 23、24](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6022>) 再次用到定义 8。现在固定一项活动的一个方面。这里的 V 表示就此而言出于德性，A 是就此而言为活动者。按第三部命题 1 和 3，在这方面主动，认识根据就是充分观念 K₀。命题 24 把这种依理解而行写成由理性引导 R₀。它在结尾回用命题 22 绎理，把谋求自身利益 U 作为基础。这个方向单列出来，因为前一式只排除了先于保存自身的德性。

`V ↔ A，A ↔ K₀，R₀ ↔ K₀，V → U ⊢ V ↔ (R₀ ∧ U)`

<!-- generated -->
用于 [理性所追求的是理解](#理性所追求的是理解)　·　[Lean](Spinoza.lean#L162)
<!-- /generated -->

### 理性所追求的是理解
<!-- step:seeksUnderstanding -->

[命题 26](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6047>) 再取第三部命题 6、7 的努力与本质。就心灵清楚分明地理解而言，才说到理性的本质。斯宾诺莎根据第二部命题 40 从充分观念所得仍为充分观念的规定，把出于理性的努力归结为理解。记努力求理解为 Q，把命题 26 的这一结论用到前面的德性行动上，后面论众人共有的善和为他人所求的善都要用到它。

`V ↔ (R₀ ∧ U)，R₀ → Q ⊢ V → R₀ ∧ Q`

<!-- generated -->
取用 [依自身本性的法则行动](#依自身本性的法则行动)　·　用于 [追求德性的人也愿他人理解](#追求德性的人也愿他人理解)　·　[Lean](Spinoza.lean#L165)
<!-- /generated -->

### 心灵最高的善在于认识神
<!-- step:highestKnowledge -->
[第四部命题 28](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6084>)再次引用第一部命题 15。绝对无限的神是一切事物借以被理解者。按照第四部命题 26、27，受理性引导时，心灵努力求理解，并据此衡量有益于它的事物。用 x ≼ g 表示在这种衡量下，认识 x 的价值不高过认识神。把从普遍依存到认识价值的判断单列为 R。这里能得到的是就可理解对象而言的最高项，记为 Top(g)。

`L, C(g), R ≡ ∀x((C(x) ∧ Through(x,g)) → x ≼ g) ⊢ C(g) ∧ ∀x(C(x) → x ≼ g)`

<!-- generated -->
取用 [凡存在的都在神之中](#凡存在的都在神之中)　·　用于 [最高的善可以共同享有](#最高的善可以共同享有)、[第三种认识带来伴有自知的喜悦](#第三种认识带来伴有自知的喜悦)　·　[Lean](Spinoza.lean#L179)
<!-- /generated -->

### 最高的善可以共同享有
<!-- step:commonGood -->
[命题 36](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6299>)把两条路径合并。依命题 24 和 26，追求德性的人依理性行动，努力求理解。上一步确定了他们所求的最高善。第二部命题 47 则把这种认识的根据落实到每个心灵。取同一个 g，便有一个最高项，且每个心灵都对它的本质有充分认识。式中共同性止于此。斯宾诺莎还论及人人同等享有这一善的可能性，限定在人具有相同本性的方面。

`Top(g), ∀h K(h,g) ⊢ ∃y(Top(y) ∧ ∀h K(h,y))`

<!-- generated -->
取用 [人的心灵对神的本质有充分认识](#人的心灵对神的本质有充分认识)、[心灵最高的善在于认识神](#心灵最高的善在于认识神)　·　[Lean](Spinoza.lean#L185)
<!-- /generated -->

### 追求德性的人也愿他人理解
<!-- step:understandingForOthers -->

[命题 37](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6324>) 第一个证明又加入关于人对人的用处的论据。命题 35 绎理一说，就人依理性而生活而言，人最有益于人。h 遍历其余的人，B(h) 记 h 在依理性而生活时对我的益处。依命题 19，受理性引导而追求对自己有益的事物，便会努力使他人也依理性而生活，记为 W(h)。再以命题 26 对理性所追求的善的规定解释 W，就得到愿他人理解的 Y(h)。这样，自己所求的 Q 又成了自己愿他人获得的东西。命题后半还论到这份欲望随对神的认识而增长。

`V → R₀ ∧ Q，∀h B(h)，∀h [(R₀ ∧ B(h)) → W(h)]，∀h [W(h) → Y(h)] ⊢ V → Q ∧ ∀h Y(h)`

<!-- generated -->
取用 [理性所追求的是理解](#理性所追求的是理解)　·　[Lean](Spinoza.lean#L191)
<!-- /generated -->

## 第五部　身体的变状、直观与理智之爱

### 身体的各种变状都可联系到神的观念
<!-- step:referImages -->
[第五部命题 14](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8009>)从命题 4 所说的“某个”清楚分明的概念入手。就任何一种身体变状 x，心灵都能形成关于它的某个清楚分明的概念 i，记作 P(x,i)。由此知道 x 可以被理解。把 L 用于这个 x，便知它要通过神才能被理解。命题 14 据此说，心灵能把这种变状联系到神的观念。记这种能力为 J(x,g)，最后一条规则表示这一步联系。

`L, ∀x(变状(x) → ∃i P(x,i)), ∀xi(P(x,i) → C(x)), ∀xiz((P(x,i) ∧ Through(x,z)) → J(x,z)) ⊢ ∀x(变状(x) → J(x,g))`

<!-- generated -->
取用 [凡存在的都在神之中](#凡存在的都在神之中)　·　[Lean](Spinoza.lean#L203)
<!-- /generated -->

[命题 15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8015>)进一步用第三部命题 53。清楚理解自身及其情感的人喜悦，这喜悦伴有神的观念，于是爱神。接下来关于理智之爱的证明还要说明第三种认识如何发生作用。

### 第三种认识带来伴有自知的喜悦
<!-- step:satisfaction -->
[命题 25](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8214>)回到第二部命题 40 附释 2，从对神的某些属性的充分观念进到个物本质的充分认识。命题 24 说，越理解个物，就越理解神。于是可以用第四部命题 28 已得的最高项来说明这份努力。[命题 27](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8234>)据此论心灵向最高完善的过渡，又依第二部命题 43 写出对自身及自身德性的意识。

下式以 T 表示在实行第三种认识，U₃(y) 表示这种认识达到 y，J₃ 表示随这种完善而有的喜悦，A 表示自知。把知识达到最高项与喜悦相连的一步合写为一项根据，省去比较喜悦程度的细分。

`Top(g), T → U₃(g), ∀y((U₃(y) ∧ Top(y)) → J₃), T → A ⊢ T → J₃ ∧ A`

<!-- generated -->
取用 [心灵最高的善在于认识神](#心灵最高的善在于认识神)　·　用于 [以神为原因的观念伴随这种喜悦](#以神为原因的观念伴随这种喜悦)　·　[Lean](Spinoza.lean#L228)
<!-- /generated -->

### 以神为原因的观念伴随这种喜悦
<!-- step:loveFromKnowledge -->
[命题 32 及绎理](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8332>)沿用这份喜悦和对自身的意识，依命题 30 将心灵对自身的认识同对神的认识相联。所伴随的如今是作为原因的神的观念 B。绎理又明说是在神永恒这一方面理解神。由这种认识生出的爱称为对神的理智之爱，记作 L₃。这里从正在进行的第三种认识 T 推得由它生出的爱。

`T → J₃ ∧ A, (T ∧ A) → B, L₃ ↔ J₃ ∧ B ⊢ T → L₃`

<!-- generated -->
取用 [第三种认识带来伴有自知的喜悦](#第三种认识带来伴有自知的喜悦)　·　用于 [幸福在心灵的活动本身](#幸福在心灵的活动本身)　·　[Lean](Spinoza.lean#L233)
<!-- /generated -->

### 幸福在心灵的活动本身
<!-- step:blessedActivity -->
[命题 42](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8576>)借命题 36 及附释将幸福归于这种爱。要看出它何以就是德性，还要回到[第三部命题 1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3222>)及命题 3、59。就心灵有充分观念而言，它有所行动。

命题 42 再次引用命题 32 绎理时，取用的是这份爱的来源。用 O₃ 表示这份爱源于第三种认识。既已指明所说的爱是 L₃，就能按它的来源把它归到心灵凭充分观念而有的活动。T 标记认识活动，O₃ 标记这份爱的来由。依第四部定义 8，人的能力就其能依自身本性而发生作用而言，正是德性。下式中的行动和德性都专指这份爱所体现的活动。

`T → L₃, 幸福 ↔ L₃, L₃ → O₃, O₃ → 源于充分观念, 源于充分观念 → 行动, 德性 ↔ 行动 ⊢ (T → 幸福) ∧ (幸福 → 行动 ∧ 德性)`

<!-- generated -->
取用 [以神为原因的观念伴随这种喜悦](#以神为原因的观念伴随这种喜悦)　·　[Lean](Spinoza.lean#L242)
<!-- /generated -->

### 享有这种爱时心灵对情感的能力
<!-- step:strengthOfRestraint -->
[命题 42 证明后半](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8576>)另用三个比较。就同一心灵的两种情形 x、y 比较，以 B(x,y) 表示在 x 中更多享有这种爱。斯宾诺莎在这里援引命题 32，说心灵理解得更多，记作 K₊。命题 3 绎理把对一种情感的认识和对它的控制联系起来。命题 42 的证明将它用到心灵对情感的能力上，记这种能力的增大为 P₊。再用命题 38，得到心灵受有害情感支配更少，记作 S₋。

`∀xy(B(x,y) → K₊(x,y)), ∀xy(K₊(x,y) → P₊(x,y)), ∀xy(K₊(x,y) → S₋(x,y)) ⊢ ∀xy(B(x,y) → K₊(x,y) ∧ P₊(x,y) ∧ S₋(x,y))`

<!-- generated -->
用于 [享有幸福增进节制欲望的能力](#享有幸福增进节制欲望的能力)　·　[Lean](Spinoza.lean#L254)
<!-- /generated -->

### 享有幸福增进节制欲望的能力
<!-- step:powerOverAppetites -->

[第五部命题 42](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8576>) 在这两项比较之后用 「atque adeo」 把结论落到节制欲望上。这里把[这一步的适用范围](../../catalog/texts/Spinoza.md#spn-133)写在第二项前提里。C(x) 指心灵在 x 中有节制这些欲望的能力。于是，享有这种爱本身就能说明节制的能力从何而来。斯宾诺莎在本命题开头所说的幸福即德性，也由此落实在这种能力的来源上。

`∀xy [B(x,y) → K₊(x,y) ∧ P₊(x,y) ∧ S₋(x,y)]，∀xy [(P₊(x,y) ∧ S₋(x,y)) → C(x)] ⊢ ∀xy [B(x,y) → K₊(x,y) ∧ C(x)]`

<!-- generated -->
取用 [享有这种爱时心灵对情感的能力](#享有这种爱时心灵对情感的能力)　·　[Lean](Spinoza.lean#L263)
<!-- /generated -->

## 自然权利的范围

### 尽其所能保持自身
<!-- step:naturalEffort -->

[《神学政治论》第十六章](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XVI#:~:text=Et%20quia%20lex%20summa%20naturae>)从自然全体的能力说到各个体以确定方式存在和行动的能力。书中把全自然的能力归于所有个体合在一起的能力，又写道，每一物都尽其所能力求保持自身的状态。把这个说法与[《伦理学》第三部命题 6](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3436>)合读，沿用前面从个物的能力和对毁灭的抵抗所得的 S₀。固定这个个体，C(b) 指其自然能力所及，R(b) 指其自然权利所及，e 指它实际作出的保存自身的努力。结论说这份努力在它的权利范围内。能否继续生存还受外因影响。

`S₀, ∀b(R(b) ↔ C(b)), S₀ → C(e) ⊢ S₀ ∧ R(e)`

<!-- generated -->
取用 [个物以确定的方式表现神的能力](#个物以确定的方式表现神的能力)　·　用于 [欲求在个体身上发生效力](#欲求在个体身上发生效力)　·　[Lean](Spinoza.lean#L276)
<!-- /generated -->

### 欲求在个体身上发生效力
<!-- step:appetiteAndRight -->

[《政治论》第二章 §§2–5](<https://fr.wikisource.org/wiki/Trait%C3%A9_politique/Du_Droit_naturel#:~:text=par%20tout%20app%C3%A9tit>)把自然事物得以存在和行动的力量追到神的能力。§5 讨论受盲目欲求推动的情形。D(b) 限于欲求实际上决定这一个体作出的事。即使欲求另有理性之外的起因，它所引起的行为也表现这个体力求保存自己的自然能力。前文第四部命题 24 从充分观念说明依德性而行，这里判定行为属于自然权利，只用到它由个体的自然能力产生。

`S₀, ∀b(R(b) ↔ C(b)), S₀ → C(e), ∀b((S₀ ∧ D(b)) → C(b)) ⊢ R(e) ∧ ∀b(D(b) → R(b))`

<!-- generated -->
取用 [尽其所能保持自身](#尽其所能保持自身)　·　[Lean](Spinoza.lean#L283)
<!-- /generated -->

## 联合起来的众人的力量

### 合力所及的权利
<!-- step:allies -->

[《政治论》第二章 §§4、13](<https://fr.wikisource.org/wiki/Trait%C3%A9_politique/Du_Droit_naturel#:~:text=Si%20deux%20individus>)把权利与能力同范围的规定用在力量的比较上。记 P、R 为能力与自然权利的尺度，≺ 只记录原文给出的强弱。x、y 联合力量构成 j，记为 A。联合起来的能力大于各自单独的能力，是 §13 给出的根据。依同一尺度替换，得到的是全体合起来的权利。

`∀u(R(u) = P(u)), A → (P(x) ≺ P(j) ∧ P(y) ≺ P(j)), A ⊢ R(x) ≺ R(j) ∧ R(y) ≺ R(j)`

<!-- generated -->
用于 [以共同权利组织行动](#以共同权利组织行动)　·　[Lean](Spinoza.lean#L293)
<!-- /generated -->

### 以共同权利组织行动
<!-- step:civilExtent -->

[第二章 §§15–17](<https://fr.wikisource.org/wiki/Trait%C3%A9_politique/Du_Droit_naturel#:~:text=des%20droits%20communs>)写到相互救助、共同支配土地和抵御侵害。[第三章 §2](<https://fr.wikisource.org/wiki/Trait%C3%A9_politique/Du_droit_des_pouvoirs_souverains#:~:text=la%20puissance%20de%20la%20multitude>)把国家的权利落实到众人仿佛由一个心灵引导时所具有的力量。现在取上一步中合力的众人 j，另取他们已有共同权利并如此行动的情形 M。Z 是这里所说的国家权利的尺度。以 H 合记上一式的三项前提。x、y 仍按单独时计，式中保留了从各自单独到共同体的比较。

`H, M → Z = R(j), M ⊢ Z = P(j) ∧ R(x) ≺ Z ∧ R(y) ≺ Z`

<!-- generated -->
取用 [合力所及的权利](#合力所及的权利)　·　[Lean](Spinoza.lean#L302)
<!-- /generated -->

### 许诺与威吓所能促成的事
<!-- step:outsideCommand -->

[第三章 §8](<https://fr.wikisource.org/wiki/Trait%C3%A9_politique/Du_droit_des_pouvoirs_souverains#:~:text=tous%20les%20actes>)将臣民受国家支配的范围落实到许诺或威吓所能促成的行动。记 J(a) 为命令某种行为 a 落在国家的权利之内，M(x,a) 为许诺或威吓能让 x 做到 a。取原文论及一般人性的最低必要条件。若无人可受驱使做到某事，命令这种行为便超出了国家权利的范围。某一臣民拒绝服从还不足以满足这个全称条件。

`∀a(J(a) → ∃x M(x,a)) ⊢ ∀a((∀x ¬M(x,a)) → ¬J(a))`

<!-- generated -->
用于 [判断能力的保留](#判断能力的保留)　·　[Lean](Spinoza.lean#L313)
<!-- /generated -->

### 判断能力的保留
<!-- step:judgmentKept -->

[第三章 §8](<https://fr.wikisource.org/wiki/Trait%C3%A9_politique/Du_droit_des_pouvoirs_souverains#:~:text=Personne%2C%20par%20exemple%2C%20ne%20peut%20se%20dessaisir>)以使人放弃判断能力 c 为例，举到使人相信整体并不大于部分。[《神学政治论》第二十章开头](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XX#:~:text=quippe%20nemo%20jus%20suum%20naturale>)还说，即使愿意，也无人能够把自由推理和判断的能力全然转交别人，记这种完全转交为 T。斯宾诺莎随即承认，别人的话对实际判断能有极大影响。下式中自愿转交的限制单独取自第二十章。

`∀a(J(a) → ∃x M(x,a)), ∀x ¬M(x,c), ∀x ¬T(x) ⊢ ¬J(c) ∧ ¬∃x T(x)`

<!-- generated -->
取用 [许诺与威吓所能促成的事](#许诺与威吓所能促成的事)　·　[Lean](Spinoza.lean#L321)
<!-- /generated -->

## 公民提出废法意见

### 表达所见并遵行法令
<!-- step:reasonedSpeech -->

[《神学政治论》第二十章](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XX#:~:text=modo%20simpliciter%20tantum%20dicat>)接下来细列可以在保持公共和平的情况下表达意见的条件。固定一次发言，A 表示只凭理由表达和论证，排除欺诈、愤怒、仇恨和自行发布决定的意图。S 表示把行动的裁决留给最高权力，O 表示行动遵守其法令，F 表示可以这样表达意见。这几项限制取自第二十章，单凭判断能力仍然保留，推不出这项具体的言论自由。

`(A ∧ S ∧ O) → F, A, S, O ⊢ F ∧ O`

<!-- generated -->
用于 [指出法律有违健全理性](#指出法律有违健全理性)　·　[Lean](Spinoza.lean#L340)
<!-- /generated -->

### 指出法律有违健全理性
<!-- step:repealProposal -->

[第二十章的废法例](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XX#:~:text=siquis%20legem%20aliquam>)保留刚才的发言方式。公民说明一条法律有违健全理性，因而主张废除它，记为 P。他将意见提交有权立法和废法的机关裁断，期间仍遵行这条法律。斯宾诺莎称这样的公民有功于国家，记为 B。下式把这个评价同前面关于表达意见的许可合在一起，评价所依据的行为包括法令未改时仍然遵行这一项。

`(A ∧ S ∧ O) → F, (A ∧ P ∧ S ∧ O) → B, A, P, S, O ⊢ F ∧ B`

<!-- generated -->
取用 [表达所见并遵行法令](#表达所见并遵行法令)　·　[Lean](Spinoza.lean#L344)
<!-- /generated -->
