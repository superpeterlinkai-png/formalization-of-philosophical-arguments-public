# 斯宾诺莎　逐条核读

[著述与体系](../../systems/Spinoza.md) · [总目](../README.md) · [数据](../readings/18-Spinoza.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 实体、样态和通过他物而被认识

[《伦理学》第一部命题 1–3，定义 3、5，公理 4–5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit60>)

> Substantia prior est natura suis affectionibus.

实体在自身内，通过自身而被认识。样态在他物内，也通过他物而被认识。斯宾诺莎从这里说实体在本性上先于自身的样态，继而凭彼此能否通过对方被理解来考察因果关系。

### SPN-001

概念与条件　[`p1Priority`](../../chapters/Spinoza.lean#L55) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-001)

每个样态都在某个实体内、通过它被认识，该实体不能反过来通过这个样态被认识。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (x : X), (m.Mode x) ⟶ ∃ y, m.Sub y ∧ m.inOf x y ∧ m.through x y ∧ ¬ m.through y x
~~~

**范围**　程序已把有相异的实体承载者写进样态的定义，优先性取概念依赖的不对称。

### SPN-002

推论　[`p1Apart`](../../chapters/Spinoza.lean#L62) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-002)

设第一部的基本假设（P1Base）成立，其中每个实体至少有一个属性。再假定两物若有共同点，便须共享一个属性，或一方通过另一方被认识。由此可得，两个实体若无共同属性，就没有这种共同点。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x, common y x ⟶ (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y) ⟶ ∀ (y x : X), (m.Sub y) ⟶ (m.Sub x) ⟶ (¬ ∃ a, m.attr y a ∧ m.attr x a) ⟶ ¬ common y x
~~~

**范围**　实体必有属性，才可由没有共同属性断定两者相异。各实体只能通过自身被认识，因而也不能通过对方被认识。仅在一项属性上不同，还不足以排除共有别的属性。

### SPN-003

推论　[`p1NoCommon`](../../chapters/Spinoza.lean#L79) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-003)

按第一部的基本假设，认识结果须通过其原因。若两物没有共同点就不能通过前者认识后者，那么在没有共同点的两物中，前者不能是后者的原因。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x, ¬ common y x ⟶ ¬ m.through x y) ⟶ ∀ (y x : X), (¬ common y x) ⟶ ¬ m.causes y x
~~~

**范围**　按给定的两个对象排除因果关系，未另设表示不可能性的模态算子。

## 撇开样态之后的实体区分

[第一部命题 4–5 及证明，参命题 1、定义 4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit72>)

> ejusdem naturae, sive attributi

命题 4 从知性外的事物谈到属性或样态的差别。命题 5 把实体就自身考虑，撇开样态。证明中从属性有别走到同一属性的实体只能有一个，还牵涉一个属性究竟能规定什么。

### SPN-004

推论　[`p1Distinction`](../../chapters/Spinoza.lean#L87) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-004)

给定两个实际存在的实体。假定它们若在全部属性上一致，又没有单凭样态而来的区别，便是同一实体。那么两者若相异，至少有一个属性不同，或只凭样态区分。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (x y : X), m.actual x ⟶ m.actual y ⟶ m.Sub x ⟶ m.Sub y ⟶ (m.actual x ⟶ m.actual y ⟶ m.Sub x ⟶ m.Sub y ⟶ (∀ a, m.attr x a ↔ m.attr y a) ⟶ ¬ m.onlyModes x y ⟶ x = y) ⟶ x ≠ y ⟶ m.Diff x y ∨ m.onlyModes x y
~~~

**范围**　原命题说相异的事物，形式化限于实际实体，并先给了判同条件。

### SPN-005

推论　[`p1Distinguish`](../../chapters/Spinoza.lean#L99) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-005)

按第一部的基本假设，任意两个不同的实际实体至少在一个属性上有别。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x y : X), (m.actual x) ⟶ (m.actual y) ⟶ (m.Sub x) ⟶ (m.Sub y) ⟶ (x ≠ y) ⟶ m.Diff x y
~~~

**范围**　基本假设中的 discard 已承担撇开样态的论证。两组属性有别仍容许部分相同。

### SPN-006

推论　[`p1Shared`](../../chapters/Spinoza.lean#L104) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-006)

在第一部的基本假设之外，若再规定实体的每一个属性都能单独确定该实体的本质，则两个实际存在的实体只要有一个共同属性，就是同一实体。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x y : X) (a : A), (m.actual x) ⟶ (m.actual y) ⟶ (m.Sub x) ⟶ (m.Sub y) ⟶ (m.attr x a) ⟶ (m.attr y a) ⟶ x = y
~~~

**范围**　由单个属性确定本质的要求另列为 Key。这是对定义 4 中「构成本质」的具体解释。

## 两个属性范围重叠的试例

[第一部命题 5，回看命题 11、14–15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

> In rerum natura non possunt dari duae, aut plures substantiae ejusdem naturae, sive attributi.

用两个对象检查命题 5 的解释。神具有全部自然数编号的属性，另一对象在一种取法下具有全部正数编号的属性，在另一种取法下则是样态。这里试的是这组形式前提的后果。

### SPN-021

例证　[`p1Variants`](../../chapters/Spinoza.lean#L247) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-021)

在一个有两个对象的例子里，无论把第二个对象解释为另一实体还是样态，第一部的基本假设都逐项成立。

~~~text
∀ (two : 𝔹), P1Base (p1Sample two)
~~~

**范围**　表里包括概念依赖、区分、因果根据与实现条件。Key 另列，故检查时未把它算进来。

### SPN-022

反例　[`p1Overlap`](../../chapters/Spinoza.lean#L283) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-022)

在有两个实体的例子里，第一部的基本假设都成立，不可设想神不存在，但并非每个属性都规定其承载实体的本质。有一个实际存在的实体异于神，与神共有某一属性，却不在神内。

~~~text
P1Base (p1Sample true) ∧ ¬(p1Sample true).Key ∧ (p1Sample true).Necessary (p1Sample true).god ∧ (∃ x, (p1Sample true).Sub x ∧ (p1Sample true).actual x ∧ x ≠ (p1Sample true).god ∧ (∃ a, (p1Sample true).attr x a ∧ (p1Sample true).attr (p1Sample true).god a) ∧ ¬(p1Sample true).inOf x (p1Sample true).god)
~~~

**范围**　两组属性都无限，零号属性仍把它们区分开。可据此检查从命题 5 走向命题 14 和 15 的条件。

### SPN-023

推论　[`p1NoKey`](../../chapters/Spinoza.lean#L294) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-023)

在两个实体用不同标记表示各自本质的这个例子里，没有一个从自然数到两种标记的函数，能对每个实体的每个属性，都由属性编号给出该实体的本质标记。

~~~text
¬∃ f : ℕ ⟶ 𝔹, ∀ x a, (p1Sample true).Sub x ⟶ (p1Sample true).attr x a ⟶ (p1Sample true).essence x = f a
~~~

**范围**　只用一号属性就要同一个函数值同时等于两个不同标记，更换函数也无济于事。

## 实体不能由他物产生与自因

[第一部命题 6、绎理及另证，命题 7，定义 1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit96>)

> Ad naturam substantiae pertinet existere.

第一条论证由无共同属性排除另一实体作因。绎理的另证直接用认识结果须通过原因。命题 7 随即把自因及本质包含存在联系起来。

### SPN-007

推论　[`p1NoProduction`](../../chapters/Spinoza.lean#L114) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-007)

设第一部的基本假设成立，且实体的任一属性都能单独规定其本质。若两物没有共同点，就不能通过前者认识后者。若有共同点，就须共有某个属性，或一方通过另一方被认识。在这些条件下，两个相异的实际实体中，前者不能是后者的原因。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x, ¬ common y x ⟶ ¬ m.through x y) ⟶ (∀ y x, common y x ⟶ (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y) ⟶ ∀ (y x : X), (m.actual y) ⟶ (m.actual x) ⟶ (m.Sub y) ⟶ (m.Sub x) ⟶ (y ≠ x) ⟶ ¬ m.causes y x
~~~

**范围**　先由命题 5 排除共享属性，再依命题 2、3 排除因果关系。

### SPN-008

推论　[`p1External`](../../chapters/Spinoza.lean#L126) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-008)

按第一部的基本假设，给定一个实体，凡与它相异的事物都不能成为它的原因。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x y : X), (m.Sub x) ⟶ (y ≠ x) ⟶ ¬m.causes y x
~~~

**范围**　另证只须因果所要求的概念依赖与实体通过自身被认识的条件，因而也适用于外因是样态的设想。

### SPN-009

推论　[`p1Being`](../../chapters/Spinoza.lean#L130) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-009)

由第一部的基本假设可得，每个实体的本质都包含存在。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ m.entailsBeing x
~~~

**范围**　由无外因到自因，用了每个实体要么自因、要么有相异原因的补充前提 grounds，随后才使用定义 1。

## 同类限制、实在性与属性的自立

[第一部命题 8–10 及命题 10 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit119>)

> Omnis substantia est necessario infinita.

同类的另一物才能限制此物。命题 8 据此排除实体有限。命题 9 把实在性之多与属性之多相联。命题 10 的附释特别说明，可以分别认识几个属性，还不能据此数出几个实体。

### SPN-011

推论　[`p1Unbounded`](../../chapters/Spinoza.lean#L141) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-011)

按第一部的基本假设，再设实体的任一属性都规定其本质。若每个有限的实体都须有另一个实体与它共享某一属性，则没有实体在这个意义上是有限的。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (finite : X ⟶ Prop), (∀ x, m.Sub x ⟶ finite x ⟶ ∃ y a, m.Sub y ∧ y ≠ x ∧ m.attr y a ∧ m.attr x a) ⟶ ∀ (x : X), (m.Sub x) ⟶ ¬ finite x
~~~

**范围**　两个实体都通过必然性得到实际存在，才用命题 5。这里谈在同类中不受限制。

### SPN-012

概念与条件　[`p1Reality`](../../chapters/Spinoza.lean#L151) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-012)

为实在性的每项规定指定一个相应的属性。假定一物具有某项规定当且仅当它具有相应的属性，且凡物所具有的属性都有对应的规定。任取甲乙两物，若乙具备甲的全部规定，且至少多出一项，则乙也具备甲的全部属性，且至少多出一项。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (reality : X ⟶ E ⟶ Prop) (name : E ⟶ A), (∀ x e, reality x e ↔ m.attr x (name e)) ⟶ (∀ x a, m.attr x a ⟶ ∃ e, name e = a) ⟶ ∀ (x y : X), (∀ e, reality x e ⟶ reality y e) ⟶ (∃ e, reality y e ∧ ¬ reality x e) ⟶ (∀ a, m.attr x a ⟶ m.attr y a) ∧ ∃ a, m.attr y a ∧ ¬ m.attr x a
~~~

**范围**　比较用真包含来表达「更多」。同样大小的无限集合也可有这种次序，映射本身未要求单射。

### SPN-013

推论　[`p1Attribute`](../../chapters/Spinoza.lean#L165) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-013)

假定一个属性若须借助别的属性才能被认识，具有它的事物就须通过另一物被认识。那么实体的一个属性若须借助某属性才能被认识，所借助的就只能是它自身。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (needs : A ⟶ A ⟶ Prop), (∀ y a b, m.attr y a ⟶ needs a b ⟶ b ≠ a ⟶ ∃ z, z ≠ y ∧ m.through y z) ⟶ ∀ (x : X) (a : A), (m.Sub x) ⟶ (m.attr x a) ⟶ ∀ b, needs a b ⟶ b = a
~~~

**范围**　从属性间依赖到承载者间依赖是这一步加入的条件。结论只排除对别的属性的需要。

## 神的必然存在与实体的不可分

[第一部命题 11 第一证及命题 12–13，参命题 7、公理 7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit248>)

> Si negas, concipe si fieri potest, Deum non existere.

命题 11 第一证由设想神不存在推出神的本质不包含存在，与命题 7 抵触。随后两证不可分时，斯宾诺莎考察分出的部分能否保留原来实体的本性。

### SPN-010

推论　[`p1Necessity`](../../chapters/Spinoza.lean#L137) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-010)

按第一部的基本假设，对任一实体，都不可设想它不存在。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ m.Necessary x
~~~

**范围**　必然在模型中就按这一否定解释。由不可设想其不存在到实际存在另用 realize。

### SPN-014

推论　[`p1God`](../../chapters/Spinoza.lean#L177) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-014)

按第一部的基本假设，神是实体，因而不可设想神不存在。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ m.Necessary m.god
~~~

**范围**　神是实体来自定义 6 的形式前提。这里重建命题 11 的第一条证明。

### SPN-015

推论　[`p1Partition`](../../chapters/Spinoza.lean#L181) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-015)

在第一部的基本假设下，任取一个实体。若它的任何属性一旦蕴含可分性，就会使该实体成为另一个实体的原因，或使它自身的不存在可以设想，那么它没有一个属性蕴含可分性。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ ∀ (entailsDivision : A ⟶ Prop), (∀ a, m.attr x a ⟶ entailsDivision a ⟶ (∃ y, m.Sub y ∧ x ≠ y ∧ m.causes x y) ∨ m.absentConceivable x) ⟶ ∀ a, m.attr x a ⟶ ¬ entailsDivision a
~~~

**范围**　部分保留或失去实体本性各有什么后果，已压缩为给定的析取条件。

### SPN-016

推论　[`p1Indivisible`](../../chapters/Spinoza.lean#L193) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-016)

按第一部的基本假设，再设实体的任一属性都规定其本质。若分割绝对无限的实体会产生共享某属性的两个相异实体，或使神的不存在可以设想，则这种分割不能成立。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (division : Prop), (division ⟶ (∃ x y a, m.Sub x ∧ m.Sub y ∧ x ≠ y ∧ m.attr x a ∧ m.attr y a) ∨ m.absentConceivable m.god) ⟶ ¬ division
~~~

**范围**　前一支另用了单个属性规定本质的解释，后一支诉诸命题 11 第一证。

## 在神内与通过神被认识

[第一部命题 14–15 及证明](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375>)

> Quicquid est, in Deo est, et nihil sine Deo esse, neque concipi potest.

神具有一切表达实体本质的属性。若另有实体，它就会与神共有某一属性。排除这一点以后，样态所赖的实体也得到确定。

### SPN-017

推论　[`p1Actual`](../../chapters/Spinoza.lean#L203) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-017)

若第一部的基本假设成立，且实体的任一属性都规定其本质，则每个实际存在的实体都与神同一。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x) ⟶ (m.Sub x) ⟶ x = m.god
~~~

**范围**　另有实体必有属性，神包含该属性。正是在这里用到前面检验过的命题 5 强读法。

### SPN-018

推论　[`p1Unique`](../../chapters/Spinoza.lean#L208) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-018)

若第一部的基本假设成立，且实体的任一属性都规定其本质，则实际存在或可设想的实体都与神同一。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.Sub x) ⟶ (m.actual x ∨ m.conceivable x) ⟶ x = m.god
~~~

**范围**　形式假设使凡实体都能从必然性转为实际存在，证明的第二支无须再使用可设想这一条件。

### SPN-019

推论　[`p1Dependence`](../../chapters/Spinoza.lean#L215) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-019)

若第一部的基本假设成立，且实体的任一属性都规定其本质，则凡实际存在或可设想的事物，都在神内且通过神被认识。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x ∨ m.conceivable x) ⟶ m.inOf x m.god ∧ m.through x m.god
~~~

**范围**　把这两类对象都限为实体或样态，是基本假设中的 division。对样态，两项依赖共用同一承载者。

### SPN-020

概念与条件　[`p1Clauses`](../../chapters/Spinoza.lean#L223) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-020)

若第一部的基本假设成立，且实体的任一属性都规定其本质，则凡实际存在的事物都在神内，凡可设想的事物都通过神被认识。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (∀ x, m.actual x ⟶ m.inOf x m.god) ∧ (∀ x, m.conceivable x ⟶ m.through x m.god)
~~~

**范围**　分别从上条取出对应的关系，保留原句中存在和认识的不同范围。

### SPN-024

例证　[`p1DistinctMode`](../../chapters/Spinoza.lean#L303) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-024)

在另一个例子里，第一部的基本假设和每个属性都规定其承载实体本质的条件同时成立。有一个实际存在的样态与神相异，却在神内且通过神被认识。

~~~text
P1Base (p1Sample false) ∧ (p1Sample false).Key ∧ (∃ x, (p1Sample false).Mode x ∧ x ≠ (p1Sample false).god ∧ (p1Sample false).actual x ∧ (p1Sample false).inOf x (p1Sample false).god ∧ (p1Sample false).through x (p1Sample false).god)
~~~

**范围**　同一实例让两项依赖都成立，且保存实体和样态的区分。

## 从本性推出的一切与内在因

[第一部命题 16–18，命题 16 绎理 1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542>)

> infinita infinitis modis

由定义推出事物的性质，知性越能把握其中的实在性，所推出的性质也越多。命题 16 把神性所推出者说到无限知性范围内的一切。命题 17–18 随后说明这种产生何以无外在强迫，结果又何以在其原因之内。

### SPN-025

推论　[`p1Consequence`](../../chapters/Spinoza.lean#L324) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-025)

按从神性推出事物的规则，凡在无限知性范围内的对象都从神性推出，并且以神为因。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (x : X), (f.field x) ⟶ f.follows x ∧ m.causes m.god x
~~~

**范围**　规则（P1Flow）要求实际事物都在知性范围内。此范围内的每一项都落在神的某个属性所给出的性质之下，据此能从神性推出。凡如此推出的又都以神为动力因。

### SPN-026

反例　[`p1Omission`](../../chapters/Spinoza.lean#L331) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-026)

可以有一个从自然数到自然数的函数，输入不同，输出就不同，却至少有一个自然数始终不在输出之列。

~~~text
∃ output : ℕ ⟶ ℕ, (∀ i j, output i = output j ⟶ i = j) ∧ ∃ x, ∀ i, output i ≠ x
~~~

**范围**　取后继函数，零就不在输出之列。这里只检验从有无限多项推到覆盖全部的步骤。作者还用到了属性各自表达无限本质。

### SPN-027

推论　[`p1NoConstraint`](../../chapters/Spinoza.lean#L337) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-027)

给定第一部的基本假设和从神性推出事物的规则，并假定实体的任一属性都规定其本质。若凡强迫神的都须实际存在且在神之外，则神的不存在不可设想，知性所及都由神性推出，也没有什么能强迫神。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (f : P1Flow m) (forces : X ⟶ Prop), (∀ x, forces x ⟶ m.actual x ∧ ¬ m.inOf x m.god) ⟶ m.Necessary m.god ∧ (∀ x, f.field x ⟶ f.follows x) ∧ ¬ ∃ x, forces x
~~~

**范围**　最后一步取命题 15 的存在分句。自由的定义中由自身本性决定的含义，还靠前两项和因果解释来理解。

### SPN-028

推论　[`p1Immanent`](../../chapters/Spinoza.lean#L345) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-028)

给定第一部的基本假设和从神性推出事物的规则，并假定实体的任一属性都规定其本质。每一实际存在的事物都以神为因且在神内，也没有异于神的实际实体。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ x, m.actual x ⟶ m.causes m.god x ∧ m.inOf x m.god) ∧ ¬ ∃ y, m.actual y ∧ m.Sub y ∧ y ≠ m.god
~~~

**范围**　把内在因展开为因果、内在和实体唯一这几项关系。实际事物属知性范围是前提。

## 永恒与同一属性所表达的存在

[第一部命题 19–20 及证明，定义 8](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit676>)

> Dei existentia, ejusque essentia unum et idem sunt.

从自身定义即推出存在，按定义 8 是永恒。命题 20 诉诸同一些属性既说明神的永恒本质，又说明其永恒存在。

### SPN-029

推论　[`p1Eternal`](../../chapters/Spinoza.lean#L354) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-029)

按第一部的基本假设，若本质包含存在的事物都永恒，永恒实体的属性又都不受时间限制，则神永恒，神的每一属性都不受时间限制。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (eternal : X ⟶ Prop) (timeless : A ⟶ Prop), (∀ x, m.entailsBeing x ⟶ eternal x) ⟶ (∀ x a, m.Sub x ⟶ m.attr x a ⟶ eternal x ⟶ timeless a) ⟶ eternal m.god ∧ ∀ a, m.attr m.god a ⟶ timeless a
~~~

**范围**　从实体到属性的传递须明给。这里没有用一条永无末日的时间序列定义永恒。

### SPN-030

概念与条件　[`p1Identity`](../../chapters/Spinoza.lean#L363) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-030)

按第一部的基本假设，设本质包含存在的事物都永恒，永恒实体的属性都不受时间限制。若表达神本性的恰是神的属性，表达神存在的恰是其中不受时间限制的属性，那么任一属性表达神的本性，当且仅当它表达神的存在。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (eternal : X ⟶ Prop) (timeless : A ⟶ Prop), (∀ x, m.entailsBeing x ⟶ eternal x) ⟶ (∀ x a, m.Sub x ⟶ m.attr x a ⟶ eternal x ⟶ timeless a) ⟶ ∀ (nature being : A ⟶ Prop), (∀ a, nature a ↔ m.attr m.god a) ⟶ (∀ a, being a ↔ m.attr m.god a ∧ timeless a) ⟶ (∀ a, nature a ↔ being a)
~~~

**范围**　得到的是两种表达所及的属性完全相同。把它读作本质与存在本身同一，还须说明可以据此判同。

## 直接和间接推出的无限样态

[第一部命题 21–23 及证明](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit712>)

> ex absoluta natura alicujus attributi Dei

命题 21 设想从属性的绝对本性推出者仍有同类界限或一定时限，便会留下属性具在而所出者不在的情形。命题 22 增入必然无限的变状，命题 23 再从无限样态追到它所经的属性。

### SPN-031

推论　[`p1Immediate`](../../chapters/Spinoza.lean#L378) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-031)

假定凡有根源的场合都有结果。若结果受同类限制就会有根源在而结果不在的情形，若结果的持续有终点也会有这样的情形，那么结果既不受同类限制，也没有持续的终点。

~~~text
∀ (W : 𝒰) (source result : W ⟶ Prop) (bounded ends : Prop), (∀ w, source w ⟶ result w) ⟶ (bounded ⟶ ∃ w, source w ∧ ¬ result w) ⟶ (ends ⟶ ∃ w, source w ∧ ¬ result w) ⟶ ¬ bounded ∧ ¬ ends
~~~

**范围**　两种限制各自如何产生反例分别列为前提。原证以思想属性中神的观念来展开。

### SPN-032

推论　[`p1Mediated`](../../chapters/Spinoza.lean#L389) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-032)

若凡有根源的场合都有这一变状，根源与变状同在又必有结果，而同类的限制、持续的终止各会导致有根源却没有结果的情形，那么结果既不受同类限制，也没有持续的终点。

~~~text
∀ (W : 𝒰) (source modification result : W ⟶ Prop) (bounded ends : Prop), (∀ w, source w ⟶ modification w) ⟶ (∀ w, source w ⟶ modification w ⟶ result w) ⟶ (bounded ⟶ ∃ w, source w ∧ ¬ result w) ⟶ (ends ⟶ ∃ w, source w ∧ ¬ result w) ⟶ ¬ bounded ∧ ¬ ends
~~~

**范围**　居间变状随根源在每个情形中都在，承担原书对该变状必然性和无限性的要求。

### SPN-033

推论　[`p1Origin`](../../chapters/Spinoza.lean#L400) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-033)

设第一部的基本假设成立，实体的任一属性都规定其本质。凡通过神被认识的必然无限样态都由神的某一属性推出。推出可以是直接的，也可以有中介，若所推出者必然无限，中介就须是必然无限的样态。于是每个实际存在的必然无限样态，或由神的某一属性直接推出，或经由该属性上的必然无限样态推出。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (unlimited : X ⟶ Prop) (via immediate : X ⟶ A ⟶ Prop) (byMode : X ⟶ X ⟶ A ⟶ Prop), (∀ x, m.Mode x ⟶ m.through x m.god ⟶ unlimited x ⟶ ∃ a, m.attr m.god a ∧ via x a) ⟶ (∀ x a, via x a ⟶ immediate x a ∨ ∃ y, byMode x y a) ⟶ (∀ x y a, unlimited x ⟶ byMode x y a ⟶ m.Mode y ∧ unlimited y) ⟶ ∀ x, m.Mode x ⟶ m.actual x ⟶ unlimited x ⟶ ∃ a, m.attr m.god a ∧ (immediate x a ∨ ∃ y, byMode x y a ∧ m.Mode y ∧ unlimited y)
~~~

**范围**　「必然无限」由同一谓词记录。属间接路线时中介本身是样态且必然无限，须从前提取得。

## 所生事物的本质和存在

[第一部命题 24–25，命题 25 附释和绎理](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit784>)

> Deus non tantum est causa efficiens rerum existentiae, sed etiam essentiae.

被神产生之物单就本质说不包含存在。神又是事物本质的动力因。命题 25 附释重提命题 16，绎理把个别事物说成以确定方式表达属性的样态。

### SPN-034

推论　[`p1Produced`](../../chapters/Spinoza.lean#L415) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-034)

给定第一部的基本假设和从神性推出事物的规则，并假定实体的任一属性都规定其本质。若凡自因者都是实体，则每一异于神的实际事物都以神为因，其本质不包含存在。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ y, m.selfCause y ⟶ m.Sub y) ⟶ ∀ (x : X), (m.actual x) ⟶ (x ≠ m.god) ⟶ m.causes m.god x ∧ ¬ m.entailsBeing x
~~~

**范围**　先排除另一实体，再由定义 1 反推。所论对象明确排除了神自身。

### SPN-035

推论　[`p1EssenceCause`](../../chapters/Spinoza.lean#L424) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-035)

按从神性推出事物的规则，若每个实际事物的本质内容也在知性范围内，则神既产生该事物，也产生该内容。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (content : X ⟶ X), (∀ x, m.actual x ⟶ f.field (content x)) ⟶ ∀ (x : X), (m.actual x) ⟶ m.causes m.god x ∧ m.causes m.god (content x)
~~~

**范围**　沿附释从命题 16 推出，把内容也放进因果关系的对象域。正文经由公理 4 的另一证没有在此重演。

### SPN-036

推论　[`p1Expression`](../../chapters/Spinoza.lean#L431) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-036)

按第一部的基本假设，再设实体的任一属性都规定其本质。若凡在某实体内又与该实体相异的事物都表达这个实体的某一属性，则每个实际存在的样态都表达神的某一属性。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x) ⟶ (m.Mode x) ⟶ (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ a, m.attr z a ∧ m.express y a) ⟶ ∃ a, m.attr m.god a ∧ m.express x a
~~~

**范围**　由命题 15 定下承载者。这里保证至少一项，没有指定该项属性怎样被表达。

## 事物受决定而活动的原因

[第一部命题 26–27，参命题 29、公理 3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit814>)

> se ipsam indeterminatam reddere non potest

斯宾诺莎把使一物被决定去做某事的根据视作积极的实有，因而追到神为因。若这种决定仍在，就不能由该物自行取消。

### SPN-037

推论　[`p1Conditioned`](../../chapters/Spinoza.lean#L449) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-037)

给定从神性推出事物的规则和关于活动的规则。若某物已被指定做某事，就有一个以神为因的根据决定它做这件事，且它在所考察的每个情形中都做这件事。

~~~text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Flow m) ⟶ ∀ (u : P1Action m D W) (x : X) (d : D), (u.assigned x d) ⟶ ∃ r, m.causes m.god r ∧ u.determines r x d ∧ ∀ w, u.does w x d
~~~

**范围**　活动规则（P1Action）要求每项指定的活动都有实际根据。凡以神为因的事物都在各个情形中存在，决定活动的根据在哪一情形中存在，受决定者就在哪一情形中做这件事。

### SPN-038

推论　[`p1NoRelease`](../../chapters/Spinoza.lean#L470) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-038)

给定从神性推出事物的规则和关于活动的规则。设某物已被指定做某事，若它自行解除这一决定就会有一种它不做此事的情形，那么它不能自行解除这一决定。

~~~text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Flow m) ⟶ ∀ (u : P1Action m D W) (x : X) (d : D), (u.assigned x d) ⟶ ∀ (release : Prop), (release ⟶ ∃ w, ¬ u.does w x d) ⟶ ¬ release
~~~

**范围**　见证须仍属保留原因的情形域，才能与上项逐情形的结论冲突。

### SPN-042

推论　[`p1Determinate`](../../chapters/Spinoza.lean#L518) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-042)

给定第一部的基本假设、从神性推出事物的规则和活动规则，并假定实体的任一属性都规定其本质。若一物实际存在且已被指定做某事，它就在神内，并在所考察的每一种情形中都存在、都做这件事。

~~~text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ ∀ (u : P1Action m D W) (x : X) (d : D), (m.actual x) ⟶ (u.assigned x d) ⟶ m.inOf x m.god ∧ ∀ w, u.holds w x ∧ u.does w x d
~~~

**范围**　对应命题 29 的存在与作用两个方面。定理以操作已指定为条件，未给每个事物构造操作。

## 有限事物追溯到另一有限原因

[第一部命题 28 及证明，参命题 21–22](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831>)

> quae finita est, et determinatam habet existentiam

有限且有确定存在的个别物不能直接从属性的绝对本性推出，也不能只经由必然无限的变状推出。命题 28 把决定其存在和活动的条件继续追到另一有限物。

### SPN-039

推论　[`p1Predecessor`](../../chapters/Spinoza.lean#L478) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-039)

设有限物的来源只可能是属性的绝对本性、必然无限的变状，或与它相异的有限前因。若前两种来源给出的都是无限物，有限物又不能是无限物，则每一有限物都有一个与它相异的有限前因。

~~~text
∀ (X : 𝒰) (o : P1Order X) (x : X), (o.finite x) ⟶ ∃ y, o.finite y ∧ y ≠ x ∧ o.prior y x
~~~

**范围**　先列三种来源，前两种会使结果无限，排除后才留下有限前因。这里用一项关系合写存在和活动的决定。

### SPN-040

推论　[`p1Regress`](../../chapters/Spinoza.lean#L490) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-040)

设每个有限物的来源只有三种可能，或从属性的绝对本性直接推出，或经由必然无限的变状推出，或由相异的有限物决定。若前两种只会产生无限物，有限物又不能是无限物，则任取自然数 n，从任意有限物都能沿前因追溯 n 步，各项都有限，相邻两项相异。

~~~text
∀ (X : 𝒰) (o : P1Order X) (n : ℕ) (x : X), (o.finite x) ⟶ o.depth n x
~~~

**范围**　每次沿用前一步的前因存在，保证任给长度能走到。未规定不相邻位置能否重复。

### SPN-041

例证　[`p1Recurrence`](../../chapters/Spinoza.lean#L513) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-041)

两个有限项互为前因，从其中一项出发能走出任意给定的有限长度。

~~~text
(∀ n, p1Cycle.depth n true) ∧ p1Cycle.prior true false ∧ p1Cycle.prior false true
~~~

**范围**　若要确保追溯中一直遇到新事物，还须排除环路。长度条件本身允许往返。

## 知性所理解的对象和意志的决定

[第一部命题 30–32，参命题 29 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit916>)

> Intellectus actu finitus, aut actu infinitus

现实的知性所理解者都在自然之中。知性自身又是确定的思想样态，要列入被产生的自然。意志同样作为思想样态来考察，书中分别说明有限和无限的意志怎样受决定。

### SPN-043

推论　[`p1Intellect`](../../chapters/Spinoza.lean#L527) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-043)

按第一部的基本假设，再设实体的任一属性都规定其本质。若真观念的对象都实际存在，凡在某实体内又与它相异的事物都表达这实体的某一属性，则每个真观念的对象或者是神，而神至少有一个属性，或者是表达神的某个属性的样态。

~~~text
∀ (X A E I : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (object : I ⟶ X) (trueIdea : I ⟶ Prop), (∀ i, trueIdea i ⟶ m.actual (object i)) ⟶ (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ a, m.attr z a ∧ m.express y a) ⟶ ∀ (i : I), (trueIdea i) ⟶ (object i = m.god ∧ ∃ a, m.attr m.god a) ∨ (m.Mode (object i) ∧ ∃ a, m.attr m.god a ∧ m.express (object i) a)
~~~

**范围**　把知性的对象限制改写成对真观念对象的分类。神这一支只保证有属性，未规定具体把握了哪个属性。

### SPN-044

推论　[`p1NaturaNaturata`](../../chapters/Spinoza.lean#L540) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-044)

给定第一部的基本假设和从神性推出事物的规则，并假定实体的任一属性都规定其本质。若知性实际存在且是样态，它就由神性推出，在神之内且自身不是实体。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (f : P1Flow m) (intellect : X), (m.actual intellect) ⟶ (m.Mode intellect) ⟶ f.follows intellect ∧ m.inOf intellect m.god ∧ ¬ m.Sub intellect
~~~

**范围**　这里接受了知性为确定思想样态的判断，所证是据此列入被产生的自然有哪些根据。

### SPN-045

推论　[`p1Will`](../../chapters/Spinoza.lean#L549) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-045)

按关于有限物前因的规则，设自由者不受相异者决定，又设意志若无限，就由思想属性下的神决定且与之有别。那么只要意志是有限的或无限的，它就有一个与它相异的决定者，因而不自由。

~~~text
∀ (X : 𝒰) (o : P1Order X) (free : X ⟶ Prop), (∀ x, free x ⟶ ∀ y, o.prior y x ⟶ y = x) ⟶ ∀ (will godThroughThought : X), (o.infinite will ⟶ godThroughThought ≠ will ∧ o.prior godThroughThought will) ⟶ (o.finite will ∨ o.infinite will) ⟶ (∃ y, y ≠ will ∧ o.prior y will) ∧ ¬ free will
~~~

**范围**　有限一路用命题 28。无限一路把命题 23 在思想上的应用单独给出。

## 事物产生的次序

[第一部命题 33 及证明](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit984>)

> Res nullo alio modo, neque alio ordine a Deo produci potuerunt, quam productae sunt.

证明把另一次序追到另一神性，再以神的唯一性排除之。形式化检验这一步对神性与次序之间的联系有怎样的要求。

### SPN-046

推论　[`p1SingleOrder`](../../chapters/Spinoza.lean#L567) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-046)

按第一部的基本假设，再设实体的任一属性都规定其本质。给每个候选者指定一个次序。若每个可容许的次序都配给了某个可设想的实体，那每个可容许的次序都等于配给神的次序。

~~~text
∀ (X A E O : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (law : X ⟶ O) (admissible : O ⟶ Prop), (∀ o, admissible o ⟶ ∃ x, m.Sub x ∧ m.conceivable x ∧ law x = o) ⟶ ∀ o, admissible o ⟶ o = law m.god
~~~

**范围**　由同一实体到同一次序借函数的单值性完成。实际约束这一点的是由本性必然推出的论证。

### SPN-047

反例　[`p1ManyOrders`](../../chapters/Spinoza.lean#L576) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-047)

只有一个实体的例子既满足第一部的基本假设，也满足实体的任一属性都规定其本质的条件。可以取一种关系，使两个相异的次序各自都与某个实体相联，并且二者都与神相联。

~~~text
P1Base (p1Sample false) ∧ (p1Sample false).Key ∧ ∃ R : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ o, ∃ x, (p1Sample false).Sub x ∧ R x o) ∧ R true false ∧ R true true ∧ false ≠ true
~~~

**范围**　撤掉单值要求后，实体唯一仍在，却不足以单独决定次序。

## 神的力量和每物所出的结果

[第一部命题 34–36 及证明](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1110>)

> Dei potentia est ipsa ipsius essentia.

神凭其本质的必然性为自身和万物之因。命题 34 由此说力量即本质。命题 36 再从每一物以确定方式表达这种力量说到每物皆有所出。

### SPN-048

概念与条件　[`p1PowerProfile`](../../chapters/Spinoza.lean#L584) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-048)

给定第一部的基本假设和从神性推出事物的规则。若神的力量所及恰是以神为因的事物，且这些事物都在知性范围内，则神自身在其力量所及之内，任一事物在神的力量所及之内也当且仅当它从神性推出。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (f : P1Flow m) (power : X ⟶ Prop), (∀ x, power x ↔ m.causes m.god x) ⟶ (∀ x, m.causes m.god x ⟶ f.field x) ⟶ (power m.god ∧ ∀ x, power x ↔ f.follows x)
~~~

**范围**　用所及对象相同来检验力量与本质之间的联系，没有把二者写成同一个对象。

### SPN-049

推论　[`p1Power`](../../chapters/Spinoza.lean#L596) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-049)

给定第一部的基本假设、从神性推出事物的规则和活动规则。若神的力量所及恰是以神为因的事物，且这些事物都在知性范围内，则神的力量所及的每一事物都在所考察的每个情形中存在。

~~~text
∀ (X A E D W : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (u : P1Action m D W), (P1Base m) ⟶ ∀ (power : X ⟶ Prop), (∀ x, power x ↔ m.causes m.god x) ⟶ (∀ x, m.causes m.god x ⟶ f.field x) ⟶ ∀ (x : X), (power x) ⟶ ∀ w, u.holds w x
~~~

**范围**　由神为原因到各情形中存在，用了保持相应原因的存续规则。

### SPN-050

推论　[`p1Effect`](../../chapters/Spinoza.lean#L603) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-050)

给定第一部的基本假设和从神性推出事物的规则，并假定实体的任一属性都规定其本质。若凡在某个实体内且与它相异的事物都表达该实体的某一属性，凡表达神的一个属性的事物又都产生某种结果，则每一实际事物都是某事物之因。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ a, m.attr z a ∧ m.express y a) ⟶ (∀ x a, m.attr m.god a ⟶ m.express x a ⟶ ∃ y, m.causes x y) ⟶ ∀ (x : X), (m.actual x) ⟶ ∃ y, m.causes x y
~~~

**范围**　实体一支容许以神自身作结果。样态一支另用表达力量具有生产作用的条件。

## 自然的目的与落石

[第一部附录，Gebhardt II，第 80–81 页](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#80>)

> naturam finem nullum sibi praefixum habere

斯宾诺莎从以所求之善解释行动，追问这样的解释若移到神会有什么后果。石从屋顶落下砸中行人，追问风为何此时吹、人为何此时经过，也可能一直追到答不出。

### SPN-051

推论　[`p1End`](../../chapters/Spinoza.lean#L614) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-051)

若追求任一目的都意味着缺少所求的东西，而所有可能的目的中没有一项是所缺的，就没有哪一项会被当作目的来追求。

~~~text
∀ (G : 𝒰) (aim lack : G ⟶ Prop), (∀ g, aim g ⟶ lack g) ⟶ (¬ ∃ g, lack g) ⟶ ¬ ∃ g, aim g
~~~

**范围**　所用的是目的意味着欠缺这一读法。附录还细说人怎样把自己的趋利经验带到自然解释中。

### SPN-052

推论　[`p1Stone`](../../chapters/Spinoza.lean#L622) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-052)

若有两种允许的经过，在风、行人、落石三点都相同，所归目的却不同，就没有单靠这三项总能认出目的的函数。

~~~text
∀ (H V P : 𝒰) (allowed : H ⟶ Prop) (wind passer fall : H ⟶ V) (purpose : H ⟶ P) (x y : H), allowed x ⟶ allowed y ⟶ wind x = wind y ⟶ passer x = passer y ⟶ fall x = fall y ⟶ purpose x ≠ purpose y ⟶ ¬ ∃ infer : V ⟶ V ⟶ V ⟶ P, ∀ h, allowed h ⟶ infer (wind h) (passer h) (fall h) = purpose h
~~~

**范围**　两种经过都可取且所归目的不同是检验条件。原文直接呈现的是继续追问何以吹风和出行。

## 由个别思想和物体说到属性

[《伦理学》第二部命题 1–2 及证明，参第一部命题 25 绎理](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1450>)

> Cogitatio attributum Dei est

每一项个别思想都以确定方式表达神性，且要借思想这个属性才能被认识。斯宾诺莎让关于广延的证明照此进行。以下逐组对读拉丁文，分章原表第二部以后的引文仍可对照埃尔维斯英译。

### SPN-053

推论　[`p2Aspect`](../../chapters/Spinoza.lean#L641) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-053)

按第一部的基本假设，再设实体的任一属性都规定其本质。若凡在某个实体内又与它相异的事物都表达该实体的某一属性，而给定的实际样态所表达的属性只能是 a，那么神具有属性 a。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X) (a : A), (m.actual x) ⟶ (m.Mode x) ⟶ (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ b, m.attr z b ∧ m.express y b) ⟶ (∀ b, m.express x b ⟶ b = a) ⟶ m.attr m.god a
~~~

**范围**　由样态表达某属性到指明思想，须先知道这项样态作为思想来考察。

### SPN-054

推论　[`p2Attributes`](../../chapters/Spinoza.lean#L648) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-054)

设第一部的基本假设成立，实体的任一属性都规定其本质，凡在某个实体内又与它相异的事物都表达该实体的某一属性。若有实际存在的观念和物体，二者都是样态，所表达的属性分别限于思想和广延，则神既有思想属性也有广延属性。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (idea body : X) (thought extension : A), (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ b, m.attr z b ∧ m.express y b) ⟶ (m.actual idea ∧ m.Mode idea ∧ ∀ b, m.express idea b ⟶ b = thought) ⟶ (m.actual body ∧ m.Mode body ∧ ∀ b, m.express body b ⟶ b = extension) ⟶ m.attr m.god thought ∧ m.attr m.god extension
~~~

**范围**　两个实例作为前提提供。这里未列尽神的属性，也未另证两个标记有别。

## 属性之内的因果和观念的次序

[第二部命题 6–7，参第一部公理 4、命题 10](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1538>)

> Ordo, et connexio idearum idem est, ac ordo et connexio rerum.

在一个属性下考察的样态，其原因也是就这一属性考察的神。随后的命题 7 以结果的观念依赖对原因的认识，说明观念与事物的次序和联系相同。

### SPN-055

推论　[`p2Within`](../../chapters/Spinoza.lean#L659) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-055)

若结果在概念上依赖原因，而这种依赖只联系在同一属性下考察的样态，属性标记不同就不能有这项因果联系。

~~~text
∀ (M A : 𝒰) (tag : M ⟶ A) (cause needs : M ⟶ M ⟶ Prop), (∀ x y, cause x y ⟶ needs y x) ⟶ (∀ x y, needs y x ⟶ tag x = tag y) ⟶ ∀ x y, tag x ≠ tag y ⟶ ¬ cause x y
~~~

**范围**　每个被考察的样态有一个标记。由属性通过自身认识而来的同属性限制在此已给出。

### SPN-056

推论　[`p2Order`](../../chapters/Spinoza.lean#L667) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-056)

按第一部的基本假设，认识结果须通过其原因。若通过一物认识另一物就使前者的观念在次序上居先，那么每个原因的观念都先于其结果的观念。

~~~text
∀ (X A E I : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (idea : X ⟶ I) (prior : I ⟶ I ⟶ Prop), (∀ x y, m.through y x ⟶ prior (idea x) (idea y)) ⟶ ∀ x y, m.causes x y ⟶ prior (idea x) (idea y)
~~~

**范围**　证明给从事物到观念的保存方向。「先」着眼于认识的依赖关系。

### SPN-057

反例　[`p2OrderGap`](../../chapters/Spinoza.lean#L673) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-057)

在自然数上可以取两种关系，二者都从 0 连到 1，后一关系保存前者的一切联系，却独有从 0 到 2 的联系。

~~~text
∃ C D : ℕ ⟶ ℕ ⟶ Prop, C 0 1 ∧ (∀ x y, C x y ⟶ D x y) ∧ D 0 2 ∧ ¬ C 0 2
~~~

**范围**　取自然数的小于关系作较大的关系，显示单向保存离次序完全相同还差反向约束。

## 构成人心的观念以身体为对象

[第二部命题 10–13，命题 10 绎理及公理 1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1655>)

> Objectum ideae, humanam Mentem constituentis, est Corpus

人按自身本质并不必然存在。斯宾诺莎先将人的本质说明为属性的确定样态，再追到各种思想样态中本性上在先的观念，最后根据我们对身体变化的感知确定该观念所对的个别物。

### SPN-058

推论　[`p2Human`](../../chapters/Spinoza.lean#L682) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-058)

按第一部的基本假设，凡本质不包含存在的个体都不是实体。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (¬ m.entailsBeing x) ⟶ ¬ m.Sub x
~~~

**范围**　命题 10 还谈实体的存在是否构成人的本质。这里取了关于个体本身归类的结论。

### SPN-059

推论　[`p2HumanMode`](../../chapters/Spinoza.lean#L686) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-059)

若第一部的基本假设成立，且实体的任一属性都规定其本质，那么凡实际存在而本质不含存在的个体都是样态，在神内且通过神被认识。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (¬ m.entailsBeing x) ⟶ (m.actual x) ⟶ m.Mode x ∧ m.inOf x m.god ∧ m.through x m.god
~~~

**范围**　用实体与样态的分类再接第一部命题 15，未逐项说明哪些样态构成此人的本质。

### SPN-060

推论　[`p2Object`](../../chapters/Spinoza.lean#L694) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-060)

若构成心灵的观念已有对象、其对象都现实存在，而对象无限会使人必然存在，则由人无此必然性可得有一个现实且非无限的对象。

~~~text
∀ (X : 𝒰) (obj actual infinite : X ⟶ Prop), (∃ x, obj x) ⟶ (∀ x, obj x ⟶ actual x) ⟶ ∀ (N : Prop), (¬ N) ⟶ (∀ x, obj x ⟶ infinite x ⟶ N) ⟶ ∃ x, obj x ∧ actual x ∧ ¬ infinite x
~~~

**范围**　先给了对象的存在，尚未确定它就是这个身体。

### SPN-061

推论　[`p2Body`](../../chapters/Spinoza.lean#L702) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-061)

设构成此心灵的观念有对象，所有这样的对象都实际存在。人的存在并非必然，但这一观念若有无限的对象，人的存在就会是必然的。这个身体已有一项变化被感知，倘若它不是该观念的对象，它的变化就一概不会被感知。再设该观念每个对象的变化都被感知，而指定范围之外的变化均不被感知。若这观念还有其他对象，每个这样的对象就至少会有一项域外变化。由此可得，这一观念的唯一对象就是这个身体。它实际存在且并非无限，它的所有变化都被感知。

~~~text
∀ (X J : 𝒰) (obj actual infinite : X ⟶ Prop), (∃ x, obj x) ⟶ (∀ x, obj x ⟶ actual x) ⟶ ∀ (N : Prop), (¬ N) ⟶ (∀ x, obj x ⟶ infinite x ⟶ N) ⟶ ∀ (b : X) (occurs : X ⟶ J ⟶ Prop) (perceived : J ⟶ Prop), (∃ j, occurs b j ∧ perceived j) ⟶ (¬ obj b ⟶ ∀ j, occurs b j ⟶ ¬ perceived j) ⟶ (∀ x, obj x ⟶ ∀ j, occurs x j ⟶ perceived j) ⟶ ∀ (outside : J ⟶ Prop), (∀ j, outside j ⟶ ¬ perceived j) ⟶ (∀ x, x ≠ b ⟶ obj x ⟶ ∃ j, occurs x j ∧ outside j) ⟶ ((actual b ∧ ¬ infinite b) ∧ (∀ x, obj x ↔ x = b) ∧ ∀ j, occurs b j ⟶ perceived j)
~~~

**范围**　域外变化未被感知是排除第二对象的前提。构成人心的观念之对象，须同感知中也涉及的外物区分。

## 身体所受的影响、记忆和自知

[第二部命题 16、18、22–23，命题 18 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1991>)

> et simul naturam corporis externi

外物作用于人体，所生变状牵涉两者的本性。罗马人听见 pomum 就想起果子，按身体屡次同时受影响的次序联结观念。心灵认识自身，也要回到它怎样知觉身体变状的观念。

### SPN-062

推论　[`p2Joint`](../../chapters/Spinoza.lean#L724) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-062)

若这个变状由人体和外物共同产生，而每一变状的观念都包含产生该变状的每一物体的本性，那么这个变状的观念既包含人体的本性，也包含该外物的本性。

~~~text
∀ (X J : 𝒰) (b x : X) (j : J) (fromBody involves : J ⟶ X ⟶ Prop), (fromBody j b ∧ fromBody j x) ⟶ (∀ e y, fromBody e y ⟶ involves e y) ⟶ involves j b ∧ involves j x
~~~

**范围**　把共同产生给作前提。观念涉及外物的本性，还不能保证对外物有充分认识。

### SPN-063

推论　[`p2Memory`](../../chapters/Spinoza.lean#L730) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-063)

设第一项与第二项相联，第一项又受到提示。若提示恢复痕迹，痕迹沿联结传递，而有痕迹就唤起回忆，那么第二项就会被想起。

~~~text
∀ (T : 𝒰) (link : T ⟶ T ⟶ Prop) (cue trace recall : T ⟶ Prop) (x y : T), (link x y) ⟶ (cue x) ⟶ (∀ z, cue z ⟶ trace z) ⟶ (∀ u v, link u v ⟶ trace u ⟶ trace v) ⟶ (∀ z, trace z ⟶ recall z) ⟶ recall y
~~~

**范围**　共同受影响的经历以现成联系给出，未另模拟身体如何留下痕迹。

### SPN-064

推论　[`p2Reflexive`](../../chapters/Spinoza.lean#L736) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-064)

若身体确有变状，每个变状都被感知，每次感知又引出反观，对任一身体变状的反观就足以自知，那么心灵有自知，也有一项身体变状既被感知又被反观。

~~~text
∀ (J : 𝒰) (aff perceived reflected : J ⟶ Prop) (self : Prop), (∃ j, aff j) ⟶ (∀ j, aff j ⟶ perceived j) ⟶ (∀ j, perceived j ⟶ reflected j) ⟶ (∀ j, aff j ⟶ reflected j ⟶ self) ⟶ self ∧ ∃ j, aff j ∧ perceived j ∧ reflected j
~~~

**范围**　这里只取命题 23 证明中正面的一路。正文「只有就此而言」还要求其他途径不能独立成立。

## 太阳仍显得近与观念的真

[第二部命题 34–35 及命题 35 附释，参命题 17 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2407>)

> ipsum nihilominus prope adesse imaginabimur

在我们心中充分的观念，就神构成此心灵的本质而言也是充分的。谈到错误时，斯宾诺莎说即使后来得知太阳远超最初设想的约二百英尺，它仍显得近，关键在对真距离和这一想象之因的无知。

### SPN-065

推论　[`p2True`](../../chapters/Spinoza.lean#L746) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-065)

设一个观念若在此心灵中充分，那么就神构成此心灵而言，它在神中也充分。若后一种充分性保证观念为真，则在此心灵中充分的观念都真。

~~~text
∀ (A G T : Prop), (A ⟶ G) ⟶ (G ⟶ T) ⟶ A ⟶ T
~~~

**范围**　「就构成此心灵而言」保存在中间命题的解释中，证明所做的是合接两条蕴涵。

### SPN-066

例证　[`p2sun`](../../chapters/Spinoza.lean#L750) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-066)

两次观察都有太阳显近的形象，第一次未纠正，第二次已纠正。于是同一类形象分别与未纠正、已纠正共存。

~~~text
∀ (image corrected : 𝔹 ⟶ Prop), (∀ t, image t) ⟶ (¬ corrected false) ⟶ (corrected true) ⟶ (image false ∧ ¬ corrected false) ∧ (image true ∧ corrected true)
~~~

**范围**　两次观察情况是输入。由何种认识纠正先前对距离的判断仍须回到附释。

### SPN-067

推论　[`p2ImageTest`](../../chapters/Spinoza.lean#L755) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-067)

若两次都出现太阳显得近的形象，而第一次未纠正、第二次已纠正，就没有单凭这种形象是否出现，便能两次都判准是否缺乏纠正的函数。

~~~text
∀ (image corrected : 𝔹 ⟶ Prop), (∀ t, image t) ⟶ (¬ corrected false) ⟶ (corrected true) ⟶ (¬ ∃ F : Prop ⟶ Prop, ∀ t, F (image t) ↔ ¬ corrected t)
~~~

**范围**　这里仅把形象是否存在交给判别函数，关于距离和成因的知识没有随之给入。

## 共通概念、认识种类与确知

[第二部命题 38、40–41、43，命题 40 附释 1–2](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2471>)

> aeque in parte, ac in toto

诸物共有且同样在部分和整体中的规定，使形成充分观念成为可能。斯宾诺莎继而考察充分观念所推出者、理性和直观科学的真，以及有真观念时同时知道自己有真观念的根据。

### SPN-068

推论　[`p2Common`](../../chapters/Spinoza.lean#L769) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-068)

假定凡是共通而且同样存在于部分和整体中的规定，关于它的观念都充分。若每一步推论又都保持充分性，那么从这样的观念出发，经过任意有限步推论，末项都充分。

~~~text
∀ (I : 𝒰) (common equalPart adequate : I ⟶ Prop) (R : I ⟶ I ⟶ Prop), (∀ i, common i ⟶ equalPart i ⟶ adequate i) ⟶ (∀ i j, R i j ⟶ adequate i ⟶ adequate j) ⟶ ∀ (i : I), (common i) ⟶ (equalPart i) ⟶ ∀ (n : ℕ), ∀ j, P2Path R i n j ⟶ adequate j
~~~

**范围**　模型一次从一个前项推出。需要几个观念合用的步骤须另定规则。

### SPN-069

推论　[`p2Higher`](../../chapters/Spinoza.lean#L783) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-069)

假定一切认识都属想象、理性或直观科学，后两种认识都给出在此心灵中充分的观念。再设一个观念若在此心灵中充分，那么就神构成此心灵而言，它在神中也充分，而后一种充分性保证观念为真。于是理性和直观科学所得的观念都真，凡不真的都属第一种认识。

~~~text
∀ (F S U A G T : Prop), (F ∨ S ∨ U) ⟶ (S ∨ U ⟶ A) ⟶ (A ⟶ G) ⟶ (G ⟶ T) ⟶ ((S ∨ U) ⟶ T) ∧ (¬ T ⟶ F)
~~~

**范围**　从错误到第一类须用穷尽条件。这个方向容许第一类中也有真判断。

### SPN-070

推论　[`p2Certainty`](../../chapters/Spinoza.lean#L789) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-070)

设一个观念若在此心灵中充分，那么就神构成此心灵而言，它在神中也充分。后一种充分性既保证这个观念真，又保证关于它的观念在此心灵中充分。于是每个充分观念都真，关于它的观念也充分且真。

~~~text
∀ (I : 𝒰) (A G T : I ⟶ Prop) (again : I ⟶ I), (∀ i, A i ⟶ G i) ⟶ (∀ i, G i ⟶ T i) ⟶ (∀ i, G i ⟶ A (again i)) ⟶ ∀ (i : I), (A i) ⟶ T i ∧ A (again i) ∧ T (again i)
~~~

**范围**　命题 43 正文从有真观念说起，程序从充分性开始。把心中真观念接回这一前提须依证明开头的说明。

## 三角形观念所包含的肯定

[第二部命题 49 证明，参定义 2](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2886>)

> haec trianguli idea, sine hac affirmatione nec esse, nec concipi potest

三角形三个内角之和等于两直角。这一肯定离不开三角形观念，斯宾诺莎又说三角形观念也离不开这一肯定。随后援引本质的定义，把这项意愿还到观念本身。

### SPN-071

推论　[`p2EssenceOfIdea`](../../chapters/Spinoza.lean#L798) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-071)

若两项互相离开便都不能存在也不能被理解，就说前一项属于后一项的本质。若三角形内角和的这一肯定和三角形的观念在这两方面都互相依存，那么这个肯定属于该观念的本质。

~~~text
∀ (X : 𝒰) (being thought essential : X ⟶ X ⟶ Prop) (a i : X), (∀ x y, being x y ⟶ thought x y ⟶ being y x ⟶ thought y x ⟶ essential x y) ⟶ being a i ⟶ thought a i ⟶ being i a ⟶ thought i a ⟶ essential a i
~~~

**范围**　这里取第二部定义 2 后一说法的一个方向。证明先说这一肯定离开观念不能被理解，再借公理 3 说不能存在。反向也要有这两个条件。

### SPN-072

推论　[`p2ThisAffirmation`](../../chapters/Spinoza.lean#L808) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-072)

沿用前条的本质条件和这项肯定与观念之间的四项依存。若再将这项属于该观念本质的肯定视为该观念自身，就同时得到本质归属和二者的同一。

~~~text
∀ (X : 𝒰) (being thought essential : X ⟶ X ⟶ Prop) (a i : X), (∀ x y, being x y ⟶ thought x y ⟶ being y x ⟶ thought y x ⟶ essential x y) ⟶ being a i ⟶ thought a i ⟶ being i a ⟶ thought i a ⟶ (essential a i ⟶ a = i) ⟶ essential a i ∧ a = i
~~~

**范围**　末项只解释这里的 nec aliud praeter ipsam est。命题 49 随后以这项意愿可任取为由推及一切意愿。式中没有对一切相互依存的事物立判同规则。

## 观念的充分性与心灵的行动和受动

[第三部命题 1–3，参第三部定义 1–2、第二部命题 6、38、40](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3222>)

> Mens nostra quaedam agit, quaedam vero patitur

若某效果能单凭我们的本性清楚分明地理解，我们就是它的充分原因。斯宾诺莎从心灵所具观念的充分程度说明它在何种限度内行动，进而依属性分别考察思维和身体运动的决定因。

### SPN-073

推论　[`p3Effects`](../../chapters/Spinoza.lean#L820) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-073)

设每个观念都有后果，心灵是充分观念每一后果的充分原因，又是不充分观念每一后果的部分原因。那么对每个观念都能取一个后果，使两项判断同时成立。若这一观念充分，心灵就是该后果的充分原因，若这一观念不充分，心灵就是该后果的部分原因。

~~~text
∀ (I J : 𝒰) (A : I ⟶ Prop) (follows : I ⟶ J ⟶ Prop) (whole part : J ⟶ Prop), (∀ i, ∃ j, follows i j) ⟶ (∀ i j, follows i j ⟶ A i ⟶ whole j) ⟶ (∀ i j, follows i j ⟶ ¬ A i ⟶ part j) ⟶ ∀ i, ∃ j, follows i j ∧ (A i ⟶ whole j) ∧ (¬ A i ⟶ part j)
~~~

**范围**　两个条件句共用同一后果。全部解释与部分解释是否互斥，需由对原因的定义来定。

### SPN-074

推论　[`p3Distinct`](../../chapters/Spinoza.lean#L830) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-074)

若结果在概念上依赖原因，所依赖者又须与它同属一个属性，属性有别的思维和身体变化就都不能决定对方。

~~~text
∀ (M A : 𝒰) (tag : M ⟶ A) (cause needs : M ⟶ M ⟶ Prop), (∀ x y, cause x y ⟶ needs y x) ⟶ (∀ x y, needs y x ⟶ tag x = tag y) ⟶ ∀ (thinking bodilyChange : M), (tag thinking ≠ tag bodilyChange) ⟶ ¬ cause thinking bodilyChange ∧ ¬ cause bodilyChange thinking
~~~

**范围**　每种样式在此各有一个固定的属性标记。命题 2 附释另谈同一事物在不同属性下的表达。

### SPN-075

推论　[`p3source`](../../chapters/Spinoza.lean#L840) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-075)

就同一项规定，若行动或受动必有充分或不充分的来源，充分来源产生行动，不充分来源产生受动，且行动排除受动，那么发生行动当且仅当来源充分，发生受动当且仅当来源不充分。

~~~text
∀ (A I Act Pass : Prop), (Act ∨ Pass ⟶ A ∨ I) ⟶ (Act ⟶ ¬ Pass) ⟶ (A ⟶ Act) ⟶ (I ⟶ Pass) ⟶ (Act ↔ A) ∧ (Pass ↔ I)
~~~

**范围**　排除条件用于辨认这项规定的来源，同一心灵还可具备其他观念。

### SPN-076

推论　[`p3CommonAction`](../../chapters/Spinoza.lean#L848) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-076)

假定凡是共通而且同样存在于部分和整体中的规定，关于它的观念都充分，且每一步推论都保持充分性。又设每个观念都有后果，心灵是充分观念每一后果的充分原因，是不充分观念每一后果的部分原因。那么从这样的共通规定的观念出发，每条有限推理链的末项都至少有一个能全由心灵解释的后果。

~~~text
∀ (I J : 𝒰) (common equalPart adequate : I ⟶ Prop) (R : I ⟶ I ⟶ Prop), (∀ i, common i ⟶ equalPart i ⟶ adequate i) ⟶ (∀ i j, R i j ⟶ adequate i ⟶ adequate j) ⟶ ∀ (i : I), (common i) ⟶ (equalPart i) ⟶ ∀ (n : ℕ) (j : I), (P2Path R i n j) ⟶ ∀ (follows : I ⟶ J ⟶ Prop) (whole part : J ⟶ Prop), (∀ a, ∃ b, follows a b) ⟶ (∀ a b, follows a b ⟶ adequate a ⟶ whole b) ⟶ (∀ a b, follows a b ⟶ ¬ adequate a ⟶ part b) ⟶ ∃ b, follows j b ∧ whole b
~~~

**范围**　这里只需末项充分时的解释规则。对不充分观念的规定随命题 1 一并传入。

## 事物维持自身存在的努力

[第三部命题 4–7，参第一部命题 25 推论、29、34、36](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3436>)

> quantum in se est, in suo esse perseverare conatur

定义肯定所定义事物的本质。斯宾诺莎据此排除内在的毁灭原因，转而从个物以一定方式表现神的力量说到它抵抗能毁灭它的事物。命题 7 再追究从其本性必然发生的一切。

### SPN-077

推论　[`p3External`](../../chapters/Spinoza.lean#L863) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-077)

若一物的本质已获肯定，而任何内在的毁灭原因都会否定这一肯定，则凡能毁灭这物的原因都不是它的内因。

~~~text
∀ (C : 𝒰) (inside kills : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ ∀ c, kills c ⟶ ¬ inside c
~~~

**范围**　结论精确到排除内在性。如何划定个物的范围影响何者算外因。

### SPN-078

推论　[`p3Contrary`](../../chapters/Spinoza.lean#L868) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-078)

设一物的本质已获肯定，内在的毁灭原因会否定这一肯定。若凡能与该物同在一个主体中的东西都属内部，则凡能毁灭它的都不能与它同在这一主体中。

~~~text
∀ (C : 𝒰) (inside kills together : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ (∀ c, together c ⟶ inside c) ⟶ ∀ c, kills c ⟶ ¬ together c
~~~

**范围**　共处的范围由同一主体限定，原文以此说明本性相反的限度。

### SPN-079

推论　[`p3Conatus`](../../chapters/Spinoza.lean#L875) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-079)

设一物的本质已获肯定，内在的毁灭原因会否定这一肯定，凡能与该物同在一个主体中的东西都属内部。若该物有力量，而有力量就会抵抗凡不能与它共处的毁灭者，那么该物有力量且抵抗一切毁灭者。

~~~text
∀ (C : 𝒰) (inside kills together resists : C ⟶ Prop) (E power : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ (∀ c, together c ⟶ inside c) ⟶ (power) ⟶ (∀ c, power ⟶ kills c ⟶ ¬ together c ⟶ resists c) ⟶ power ∧ ∀ c, kills c ⟶ resists c
~~~

**范围**　力量如何表现为抵抗在此另作前提。命题 6 用个物表现神的力量来说明这一步。

### SPN-080

反例　[`p3ConatusGap`](../../chapters/Spinoza.lean#L882) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-080)

只取两个候选者。可以有这样的情形，事物有力量，至少一项能与它共处，凡能与它共处者都属内部。所有毁灭者既不属内部，也不能与它共处，却有一个毁灭者未遭抵抗。

~~~text
∃ power : Prop, ∃ inside kills together resists : 𝔹 ⟶ Prop, power ∧ (∀ c, kills c ⟶ ¬ inside c) ∧ (∀ c, together c ⟶ inside c) ∧ (∀ c, kills c ⟶ ¬ together c) ∧ (∃ c, together c) ∧ ∃ c, kills c ∧ ¬ resists c
~~~

**范围**　这个例子抽去力量引起抵抗的条件，显示只对同处和毁灭作规定时还留着哪一步。

### SPN-081

推论　[`p3Essence`](../../chapters/Spinoza.lean#L892) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-081)

设一物的本质已获肯定，内在的毁灭原因会否定这一肯定，凡能与它共处于同一主体的都属内部。该物有力量，这力量使它抵抗一切不能与它共处的毁灭者。再设只要该物有力量并抵抗所有毁灭者，本质的全部后果就都从努力产生。若努力的后果也全从本质产生，且后果完全相同的力量就是同一力量，则努力就是现实本质。

~~~text
∀ (P F C : 𝒰) (essence effort : P) (gives : P ⟶ F ⟶ Prop) (inside kills together resists : C ⟶ Prop) (E power : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ (∀ c, together c ⟶ inside c) ⟶ (power) ⟶ (∀ c, power ⟶ kills c ⟶ ¬ together c ⟶ resists c) ⟶ (power ⟶ (∀ c, kills c ⟶ resists c) ⟶ ∀ f, gives essence f ⟶ gives effort f) ⟶ (∀ f, gives effort f ⟶ gives essence f) ⟶ (∀ u v, (∀ f, gives u f ↔ gives v f) ⟶ u = v) ⟶ effort = essence
~~~

**范围**　从两边考察后果再据后果判同，是这里对命题 7 证明的具体重构。

## 努力的持续与心灵对它的意识

[第三部命题 8–9 及命题 9 附释，参第二部命题 23](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3459>)

> nullum tempus finitum, sed indefinitum involvit

若单从事物赖以存在的力量就能算出它灭亡的时刻，毁灭原因便在该物之内。心灵具有明晰的观念也具有混乱的观念，斯宾诺莎就这些观念说明心灵的努力，再由对身体变状的观念说明自觉。

### SPN-082

推论　[`p3Indefinite`](../../chapters/Spinoza.lean#L905) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-082)

设一物的本质已获肯定，内在的毁灭原因会否定这一肯定。若每个由事物自身限定的终期都要求有内在的毁灭原因，那么没有任何自然数时刻是这样的终期。

~~~text
∀ (C : 𝒰) (inside kills : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ ∀ (deadline : ℕ ⟶ Prop), (∀ t, deadline t ⟶ ∃ c, inside c ∧ kills c) ⟶ ¬ ∃ t, deadline t
~~~

**范围**　时间取离散的刻度。命题 8 所说的无定限在此落实为对内在终期的排除。

### SPN-083

例证　[`p3FiniteLife`](../../chapters/Spinoza.lean#L914) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-083)

可以有这样的经历，事物在第零时刻存活，在第一时刻已死。它没有内在的终期，凡能毁灭它的都在它之外，且每逢它在某一时刻存活、下一时刻不再存活，就有一个外在的毁灭者。

~~~text
∃ alive deadline : ℕ ⟶ Prop, ∃ inside kills : 𝔹 ⟶ Prop, (¬ ∃ t, deadline t) ∧ (∀ c, kills c ⟶ ¬ inside c) ∧ (∀ t, alive t ⟶ ¬ alive (t+1) ⟶ ∃ c, kills c ∧ ¬ inside c) ∧ alive 0 ∧ ¬ alive 1
~~~

**范围**　在这个解释中，外部原因使实际历时有限，同时保留努力自身无定限。

### SPN-084

推论　[`p3Awareness`](../../chapters/Spinoza.lean#L927) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-084)

设一物的本质已获肯定，内在的毁灭原因会否定这一肯定，凡与它共处于同一主体的都属内部。该物有力量，凭此抵抗不能共处的毁灭者。若它有力量且抵抗一切毁灭者，本质的全部后果就都从努力产生。努力的后果也全从本质产生，后果相同的力量又必相同。再设确有变状，每个变状都被感知，感知引起反观，对变状的反观又使心灵意识到自身本质。那么心灵就意识到它的努力。

~~~text
∀ (P F J C : 𝒰) (essence effort : P) (gives : P ⟶ F ⟶ Prop) (inside kills together resists : C ⟶ Prop) (E power : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ (∀ c, together c ⟶ inside c) ⟶ (power) ⟶ (∀ c, power ⟶ kills c ⟶ ¬ together c ⟶ resists c) ⟶ (power ⟶ (∀ c, kills c ⟶ resists c) ⟶ ∀ f, gives essence f ⟶ gives effort f) ⟶ (∀ f, gives effort f ⟶ gives essence f) ⟶ (∀ u v, (∀ f, gives u f ↔ gives v f) ⟶ u = v) ⟶ ∀ (aware : P ⟶ Prop) (aff perceived reflected : J ⟶ Prop), (∃ j, aff j) ⟶ (∀ j, aff j ⟶ perceived j) ⟶ (∀ j, perceived j ⟶ reflected j) ⟶ (∀ j, aff j ⟶ reflected j ⟶ aware essence) ⟶ aware effort
~~~

**范围**　先依抵抗和后果的条件判定努力就是现实本质，再用这一同一性替换意识的对象。命题 9 还就明晰和混乱观念共同断定努力的持续性，此处没有分情况处理。

## 能力的增减与情感的联结

[第三部命题 11 及附释、14–15，参第二部命题 7、18](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3511>)

> ejusdem rei idea Mentis nostrae cogitandi potentiam

同一物作用于身体，关于它的观念涉及心灵思维能力的变化。喜悦与悲伤指向完善程度的过渡。两个情感曾一起发生，其中一个的重现还会带出另一个，使本来不改变能力的东西偶然成为情感的原因。

### SPN-085

推论　[`p3Transition`](../../chapters/Spinoza.lean#L946) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-085)

设身体受一物作用后的状态在心灵中的对应项，等于心灵原先的状态对该物观念所作的反应。若身体能力的严格增加总伴随心灵能力的严格增加，且心灵状态相同时不算增加，那么对任一事物和起始状态，身体能力增则心灵能力增，身体能力减则心灵能力减。心灵状态不变时，身体能力既未严格增加，也未严格减少。

~~~text
∀ (C I B M : 𝒰) (idea : C ⟶ I) (image : B ⟶ M) (acts : C ⟶ B ⟶ B) (responds : I ⟶ M ⟶ M) (gain : B ⟶ B ⟶ Prop) (increase : M ⟶ M ⟶ Prop), (∀ c b, image (acts c b) = responds (idea c) (image b)) ⟶ (∀ x y, gain x y ⟶ increase (image x) (image y)) ⟶ (∀ z, ¬ increase z z) ⟶ ∀ (c : C) (b : B), (gain b (acts c b) ⟶ increase (image b) (responds (idea c) (image b))) ∧ (gain (acts c b) b ⟶ increase (responds (idea c) (image b)) (image b)) ∧ (responds (idea c) (image b) = image b ⟶ ¬ gain b (acts c b) ∧ ¬ gain (acts c b) b)
~~~

**范围**　对应结果与保存增减次序各有前提。促进与阻碍只在表现为这样的变化时才进入比较。

### SPN-086

推论　[`p3Association`](../../chapters/Spinoza.lean#L968) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-086)

已知两项曾相联、第一项再被触发，若触发留下痕迹、痕迹沿联系传递并引出回忆，回忆又唤起情感，第二项的情感就发生。

~~~text
∀ (T : 𝒰) (link : T ⟶ T ⟶ Prop) (cue trace recall : T ⟶ Prop) (x y : T), (link x y) ⟶ (cue x) ⟶ (∀ z, cue z ⟶ trace z) ⟶ (∀ u v, link u v ⟶ trace u ⟶ trace v) ⟶ (∀ z, trace z ⟶ recall z) ⟶ ∀ (affect : T ⟶ Prop), (∀ z, recall z ⟶ affect z) ⟶ affect y
~~~

**范围**　从回想形象到相应情感复现，用到专门的唤起条件。

### SPN-087

推论　[`p3Accident`](../../chapters/Spinoza.lean#L975) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-087)

设第一项受到提示，且与第二项相联。若提示恢复痕迹，痕迹沿联结传递并引出回忆，回忆又唤起情感，而第一项不改变能力、第二项改变能力，则两项有别，第一项不改变能力，且至少有一项既唤起情感又改变能力。

~~~text
∀ (T : 𝒰) (link : T ⟶ T ⟶ Prop) (cue trace recall : T ⟶ Prop) (x y : T), (link x y) ⟶ (cue x) ⟶ (∀ z, cue z ⟶ trace z) ⟶ (∀ u v, link u v ⟶ trace u ⟶ trace v) ⟶ (∀ z, trace z ⟶ recall z) ⟶ ∀ (affect : T ⟶ Prop), (∀ z, recall z ⟶ affect z) ⟶ ∀ (moves : T ⟶ Prop), (¬ moves x) ⟶ (moves y) ⟶ x ≠ y ∧ ¬ moves x ∧ ∃ z, affect z ∧ moves z
~~~

**范围**　存在见证就是所联的第二项。原文「任何事物都可能」还要求对任意给定事物说明这种联结的可能。

## 想象与我们相似者的情感

[第三部命题 27 及证明，参第二部命题 16–17](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3884>)

> rem nobis similem, et quam nullo affectu prosecuti sumus

这里保留了以前对所想象者没有情感的条件。形象是身体的变状，它的观念既包含我们身体的本性，也包含外物的本性，斯宾诺莎据二者的相似谈情感的模仿。

### SPN-088

推论　[`p3Imitation`](../../chapters/Spinoza.lean#L988) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-088)

设此形象由我们和对方的身体共同产生，凡形象都涉及产生它的每一个身体。对方与我们相似，我们先前对他没有情感，此刻借这个形象想象他有某种情感。若在这种情况下，任何涉及双方身体且呈现对方某种情感的形象都表达一种与之相似的情感，我们又感受到眼下这个形象表达的每一种情感，那么我们感受到的情感中至少有一种与想象中对方的情感相似。

~~~text
∀ (X J F : 𝒰) (b x : X) (j : J) (fromBody involves : J ⟶ X ⟶ Prop), (fromBody j b ∧ fromBody j x) ⟶ (∀ e y, fromBody e y ⟶ involves e y) ⟶ ∀ (similar : X ⟶ X ⟶ Prop) (prior : X ⟶ Prop), similar b x ⟶ ¬ prior x ⟶ ∀ (imagines : J ⟶ X ⟶ F ⟶ Prop) (felt : X ⟶ F ⟶ Prop) (expresses : J ⟶ F ⟶ Prop) (resembles : F ⟶ F ⟶ Prop) (f : F), imagines j x f ⟶ (∀ e a, involves e b ⟶ involves e x ⟶ similar b x ⟶ ¬ prior x ⟶ imagines e x a ⟶ ∃ g, expresses e g ∧ resembles g a) ⟶ (∀ g, expresses j g ⟶ felt b g) ⟶ ∃ g, felt b g ∧ resembles g f
~~~

**范围**　相似的情感由形象表达出来是关键前提。对象一侧用的是想象中的情感。

## 由心灵自身活动发生的喜悦和欲求

[第三部命题 58–59，参第三部命题 11 附释、53、第二部命题 43](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4794>)

> Cum Mens se ipsam, suamque agendi potentiam concipit, laetatur

心灵形成充分观念时也观照自身，认识自己的活动能力时感到喜悦。悲伤涉及能力降低，命题 59 用这一点来确定哪些情感能归于行动着的心灵。

### SPN-089

推论　[`p3ActiveJoy`](../../chapters/Spinoza.lean#L1003) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-089)

设一个观念若在此心灵中充分，那么就神构成此心灵而言，它在神中也充分。后一种充分性既保证这个观念真，又保证关于它的观念充分。若心灵确有充分观念，观念充分便引出活动，关于一个观念的观念为真又会带来喜悦，那么至少有一次心灵的活动伴随喜悦。

~~~text
∀ (I : 𝒰) (A G T : I ⟶ Prop) (again : I ⟶ I), (∀ i, A i ⟶ G i) ⟶ (∀ i, G i ⟶ T i) ⟶ (∀ i, G i ⟶ A (again i)) ⟶ ∀ (i : I), (A i) ⟶ ∀ (active joy : I ⟶ Prop), (∀ j, A j ⟶ active j) ⟶ (∀ j, T (again j) ⟶ joy j) ⟶ ∃ j, active j ∧ joy j
~~~

**范围**　认识自身活动所生的喜悦在这里作前提。命题 58 还论及主动的欲求。

### SPN-090

推论　[`p3ActiveKinds`](../../chapters/Spinoza.lean#L1011) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-090)

若情感尽属喜悦、欲求或悲伤，悲伤蕴含能力减损，行动排除减损，主动情感就属喜悦或欲求。

~~~text
∀ (F : 𝒰) (act joy desire pain loss : F ⟶ Prop), (∀ x, joy x ∨ desire x ∨ pain x) ⟶ (∀ x, pain x ⟶ loss x) ⟶ (∀ x, act x ⟶ ¬ loss x) ⟶ ∀ x, act x ⟶ joy x ∨ desire x
~~~

**范围**　三类的列举取自先前的情感定义，结论中的「或」允许兼具。

## 外因的力量与情感的抑制

[第四部公理、命题 3、7 及推论、14–15，参第二部命题 12、第三部命题 5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5639>)

> nisi per affectum contrarium, et fortiorem affectu coërcendo

在自然中总有力量更大的事物。斯宾诺莎先谈身体所受变状怎样被更强又相反的变状消除，再用情感之间的这一关系来说明，纵然欲求出于对善恶的真知，别的欲求仍可遏制它。

### SPN-091

推论　[`p4outside`](../../chapters/Spinoza.lean#L1031) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-091)

若每物在给定关系下都有后继，则从每物出发，任给一个自然数都有一条相应长度的链。

~~~text
∀ (X : 𝒰) (R : X ⟶ X ⟶ Prop), (∀ x, ∃ y, R x y) ⟶ ∀ (x : X) (n : ℕ), ∃ y, P4Chain R x n y
~~~

**范围**　逐步找出后继也容许回到原点。原文的「更有力」还需严格比较，程序未给关系加这种限制。

### SPN-092

推论　[`p4check`](../../chapters/Spinoza.lean#L1041) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-092)

若抑制者自身是情感，抑制要求相应身体变状既相反又更强，这两种关系又传到情感，抑制者便是更强的相反情感。

~~~text
∀ (B F : 𝒰) (body : F ⟶ B) (affect : F ⟶ Prop) (S T : B ⟶ B ⟶ Prop) (C O R : F ⟶ F ⟶ Prop), (∀ i j, C i j ⟶ S (body i) (body j) ∧ T (body i) (body j)) ⟶ (∀ i j, C i j ⟶ affect i) ⟶ (∀ i j, S (body i) (body j) ⟶ O i j) ⟶ (∀ i j, T (body i) (body j) ⟶ R i j) ⟶ ∀ i j, C i j ⟶ affect i ∧ O i j ∧ R i j
~~~

**范围**　推理从已经发生的抑制回溯其所需条件。

### SPN-093

推论　[`p4truth`](../../chapters/Spinoza.lean#L1052) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-093)

设凡抑制者都是情感，其身体变状与被抑制者的身体变状相反且更强，这两种关系又都传到相应的情感。若认识单就其真而言不算情感，则对于任一对象，认识单就其真而言不能抑制它，力量不比它更强时也不能抑制它。

~~~text
∀ (B F : 𝒰) (body : F ⟶ B) (affect : F ⟶ Prop) (S T : B ⟶ B ⟶ Prop) (C O R : F ⟶ F ⟶ Prop), (∀ i j, C i j ⟶ S (body i) (body j) ∧ T (body i) (body j)) ⟶ (∀ i j, C i j ⟶ affect i) ⟶ (∀ i j, S (body i) (body j) ⟶ O i j) ⟶ (∀ i j, T (body i) (body j) ⟶ R i j) ⟶ ∀ (truthAlone : F ⟶ Prop), (∀ i, truthAlone i ⟶ ¬ affect i) ⟶ ∀ (k f : F), (truthAlone k ⟶ ¬ C k f) ∧ (¬ R k f ⟶ ¬ C k f)
~~~

**范围**　第四部命题 8 使同一认识还可就情感而言接受力量比较。

### SPN-094

推论　[`p4overcome`](../../chapters/Spinoza.lean#L1064) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-094)

若欲求强度有上界且有相反项超过此界，再给定较强的相反项能抑制较弱项，就有强于该欲求且抑制它的项。

~~~text
∀ (F : 𝒰) (intensity : F ⟶ ℕ) (opposes checks : F ⟶ F ⟶ Prop) (limit : ℕ) (d : F), (intensity d ≤ limit) ⟶ (∃ e, opposes e d ∧ limit < intensity e) ⟶ (∀ i j, opposes i j ⟶ intensity j < intensity i ⟶ checks i j) ⟶ ∃ e, intensity d < intensity e ∧ checks e d
~~~

**范围**　超过此界的相反项须另给。最后一步把命题 7 的必要条件用作充分条件。

### SPN-095

反例　[`p4forceGap`](../../chapters/Spinoza.lean#L1073) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-095)

以自然数表示强度。可以有一组相反与抑制关系，抑制总来自较强的相反项，也确有抑制发生，却有较强的相反项未能抑制较弱项。

~~~text
∃ O C : ℕ ⟶ ℕ ⟶ Prop, (∀ i j, C i j ⟶ O i j ∧ j < i) ∧ (∃ i j, C i j) ∧ (∃ i j, O i j ∧ j < i ∧ ¬ C i j)
~~~

**范围**　例中以数值不同为相反，以至少高两级为抑制。二级能抑制零级，一级却不能。数字只是为检验上项所加的充分条件而取的次序。

## 依理性活动与追求自身所需

[第四部定义 8、命题 22 推论、23–24，参第三部命题 1、3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6022>)

> ex ductu rationis agere, vivere, suum esse conservare

斯宾诺莎按事物凭自身本性的规律能作什么来界定德性，据此考察行动在多大限度内出于理解。命题 24 将依理性行动、生活和保存自身连在一起，以寻求对自身有益者为基础。

### SPN-096

推论　[`p4virtue`](../../chapters/Spinoza.lean#L1096) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-096)

就一项规定而言，设行动与受动都须有充分或不充分的来源，充分的来源带来行动，不充分的来源带来受动，行动排除受动。若出于德性等同于行动，则出于德性当且仅当来源充分，来源不充分就排除德性。

~~~text
∀ (m : P4Motive), ((m.virtue ↔ m.adequate) ∧ (m.inadequate ⟶ ¬ m.virtue))
~~~

**范围**　判定所据是此次活动由何种观念决定，结论的范围限于该方面。

### SPN-097

推论　[`p4reason`](../../chapters/Spinoza.lean#L1102) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-097)

在行动与受动按来源的充分与否分别确定、出于德性等同于行动的条件下，若循理性当且仅当出于充分观念，且凡出于德性都追求自身之利，则出于德性当且仅当既循理性又追求自身之利。

~~~text
∀ (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue ⟶ interest) ⟶ (m.virtue ↔ reason ∧ interest)
~~~

**范围**　反向论证单用理性通往充分性的规定，谋求自身之利由德性推出。

## 认识神作为众人可以同得的至善

[第四部命题 26–28、36，参第一部命题 15、第二部命题 47](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6084>)

> Summum Mentis bonum est Dei cognitio

凡能理解的事物都不能离开神来构想。斯宾诺莎以此论证认识神对心灵最有用，又援用人人对神永恒无限本质的认识来说明从德性所求的至善可为众人共有。

### SPN-098

推论　[`p4highest`](../../chapters/Spinoza.lean#L1110) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-098)

按第一部的基本假设，再设实体的任一属性都规定其本质。若神可被构想，且凡可被构想的事物在认识价值上都不高于构想它所凭借者，则神可被构想，所有可被构想的事物在认识价值上都不高于神。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (below : X ⟶ X ⟶ Prop), (m.conceivable m.god) ⟶ (∀ x y, m.conceivable x ⟶ m.through x y ⟶ below x y) ⟶ m.conceivable m.god ∧ ∀ x, m.conceivable x ⟶ below x m.god
~~~

**范围**　由概念依赖到认识价值的次序须另立规则。这种次序容许并列。

### SPN-099

推论　[`p4shared`](../../chapters/Spinoza.lean#L1116) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-099)

按第一部的基本假设，再设实体的任一属性都规定其本质。若神可被构想，人人都能认识神，且凡可被构想的事物在认识价值上都不高于构想它所凭借者，那么就有同一个人人都能认识的可构想对象，所有可构想者的认识价值都不高于它。

~~~text
∀ (X A E H : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (below : X ⟶ X ⟶ Prop), (m.conceivable m.god) ⟶ (∀ x y, m.conceivable x ⟶ m.through x y ⟶ below x y) ⟶ ∀ (canKnow : H ⟶ X ⟶ Prop), (∀ a, canKnow a m.god) ⟶ ∃ x, m.conceivable x ∧ (∀ y, m.conceivable y ⟶ below y x) ∧ ∀ a, canKnow a x
~~~

**范围**　同一对象可由众人认识在此取自前提。原文「同样能够享受」中的享受程度另需解释。

## 同依理性生活与为他人求善

[第四部命题 35 及推论 1、36–37，参命题 19、26、31 推论](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6324>)

> reliquis hominibus etiam cupiet

依理性生活的人彼此最有益。由此斯宾诺莎说明循理性者为何也要促成别人依理性生活，而就心灵而言，这也就是要别人理解。命题 37 末尾再联系对神的认识程度。

### SPN-100

推论　[`p4agreement`](../../chapters/Spinoza.lean#L1124) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-100)

若循理性者判断自己的行为为善，所判断的善合乎人之善，而人之善惠及每个人，则循理性者的每项行为都惠及每个人。

~~~text
∀ (H D : 𝒰) (reason : H ⟶ Prop) (does : H ⟶ D ⟶ Prop) (judges : H ⟶ D ⟶ Prop) (humanGood : D ⟶ Prop) (helps : D ⟶ H ⟶ Prop), (∀ a d, reason a ⟶ does a d ⟶ judges a d) ⟶ (∀ a d, reason a ⟶ judges a d ⟶ humanGood d) ⟶ (∀ d, humanGood d ⟶ ∀ b, helps d b) ⟶ ∀ a b d, reason a ⟶ does a d ⟶ helps d b
~~~

**范围**　由合乎人性到逐人有益取决于最后一项全称前提。这里截取命题 35 证明中谈相合的一步。

### SPN-101

推论　[`p4others`](../../chapters/Spinoza.lean#L1132) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-101)

设行动和受动分别由充分与不充分的来源决定，出于德性等同于行动，循理性等同于出于充分观念，且德性使人追求自身之利。再设每个人依理性生活都有益于我们。若我们循理性，就愿每一个这样有益于我们的人依理性生活，而愿他这样生活就会愿他获得理解。于是出于德性就会愿人人获得理解。

~~~text
∀ (H : 𝒰) (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue ⟶ interest) ⟶ ∀ (useful seekReason seekUnderstanding : H ⟶ Prop), (∀ b, useful b) ⟶ (∀ b, reason ⟶ useful b ⟶ seekReason b) ⟶ (∀ b, seekReason b ⟶ seekUnderstanding b) ⟶ m.virtue ⟶ ∀ b, seekUnderstanding b
~~~

**范围**　为他人谋求理性生活的欲求有专门的前提，原文论及的认识神的深浅没有量化。

### SPN-102

反例　[`p4shareGap`](../../chapters/Spinoza.lean#L1142) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-102)

在两人的例子中，双方都能认识同一对象，也都为自己求善，却至少有一人不为另一人求善。

~~~text
∃ canKnow wantsFor : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ a, canKnow a true) ∧ (∀ a, wantsFor a a) ∧ ¬ (∀ a b, wantsFor a b)
~~~

**范围**　例中各自只为自己谋求，抽去的正是上一项从理性和有益推出欲求的关系。

## 城邦中依共同决定生活的自由

[第四部命题 73，参命题 37 附释 2、63、66 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7285>)

> ubi ex communi decreto vivit

由理性所引导者为了保存自身而顾及共同生活和共同利益，因而愿依城邦共同决定生活。原证排除了对惩罚的畏惧在这种服从中起决定作用。

### SPN-103

推论　[`p4citizen`](../../chapters/Spinoza.lean#L1148) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-103)

设行动和受动分别由充分与不充分的来源决定，出于德性等同于行动，循理性等同于出于充分观念，德性使人追求自身之利。再设每个人依理性生活都有益于我们。若我们循理性，就愿每一个这样有益于我们的人依理性生活，而愿他这样生活就会愿他获得理解。若出于恐惧便不属循理性，愿人人获得理解又使人愿依共同法律生活，那么出于德性者就愿依共同法律生活，且不受恐惧驱使。

~~~text
∀ (H : 𝒰) (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue ⟶ interest) ⟶ ∀ (useful seekReason seekUnderstanding : H ⟶ Prop), (∀ b, useful b) ⟶ (∀ b, reason ⟶ useful b ⟶ seekReason b) ⟶ (∀ b, seekReason b ⟶ seekUnderstanding b) ⟶ ∀ (fear commonLaw : Prop), (fear ⟶ ¬ reason) ⟶ ((∀ b, seekUnderstanding b) ⟶ commonLaw) ⟶ m.virtue ⟶ commonLaw ∧ ¬ fear
~~~

**范围**　由谋求理解到愿守法律是新增的社会条件，结论尚未比较自由程度。

### SPN-104

概念与条件　[`p4civilPower`](../../chapters/Spinoza.lean#L1164) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-104)

若独处能做的事在城邦中全都能做，且有些在城邦中能做的事独处不能做，则独处可行的活动都在城邦可行的范围内，反向包含却不成立。

~~~text
∀ (D : 𝒰) (alone civic : D ⟶ Prop), (∀ d, alone d ⟶ civic d) ⟶ (∃ d, civic d ∧ ¬ alone d) ⟶ (∀ d, alone d ⟶ civic d) ∧ ¬ (∀ d, civic d ⟶ alone d)
~~~

**范围**　这是用可行活动的范围解释更自由的一种方案。保留独处时的每项可能是很强的条件。

## 对情感形成清楚分明的观念

[第五部命题 3、4 及推论、附释，参第二部命题 21 附释、第三部命题 3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7748>)

> aliquem clarum, et distinctum non possumus formare conceptum

命题 3 从混乱观念说到清楚分明的认识怎样消除受动，命题 4 由身体间的共有规定说明，对每个变状我们都能形成某种清楚分明的概念。附释保留认识可以只及一部分的情形。

### SPN-105

推论　[`p5clear`](../../chapters/Spinoza.lean#L1172) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-105)

设充分的观念引出行动，而行动排除同一方面的受动。若对情感形成清楚分明的认识便有充分观念，那么有此认识时，心灵在该方面行动而不受动。

~~~text
∀ (m : P4Motive) (clear : Prop), (clear ⟶ m.adequate) ⟶ clear ⟶ m.acting ∧ ¬ m.passive
~~~

**范围**　「一形成就停止」的前后次序在此收为清楚认识成立时的判断。

### SPN-106

推论　[`p5aspects`](../../chapters/Spinoza.lean#L1182) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-106)

设每种情感都有一个方面能在该情感容许的某种情形中得到清楚分明的认识。若无论在哪一方面和情形下，清楚分明的认识都带来充分性，充分性引出行动，行动又排除同一方面的受动，那么每种情感都至少有一个方面能在它容许的某种情形中免于受动。

~~~text
∀ (F D W : 𝒰) (aspect : F ⟶ D ⟶ Prop) (possible : F ⟶ W ⟶ Prop) (m : D ⟶ W ⟶ P4Motive) (clear : D ⟶ W ⟶ Prop), (∀ f, ∃ d w, aspect f d ∧ possible f w ∧ clear d w) ⟶ (∀ d w, clear d w ⟶ (m d w).adequate) ⟶ ∀ f, ∃ d w, aspect f d ∧ possible f w ∧ ¬ (m d w).passive
~~~

**范围**　情形和方面都随所考察的情感选取，保留了原文「能够」的语气。

### SPN-107

例证　[`p5partial`](../../chapters/Spinoza.lean#L1191) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-107)

让两种情感各有两个方面。可以使每种情感各有一个方面得到清楚分明的认识，凡得到这种认识的方面都免于受动，同时每种情感仍各有一个方面受动。

~~~text
∃ clear passive : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ f, ∃ d, clear f d) ∧ (∀ f d, clear f d ⟶ ¬ passive f d) ∧ (∀ f, ∃ d, passive f d)
~~~

**范围**　具体取情感标号和方面标号相合者为清楚、相异者为受动。

## 由自知的喜悦到爱神

[第五部命题 14–15、17 及推论，参第一部命题 15、20 推论 2、第三部命题 53 与情感定义 2–3、6](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8015>)

> idque concomitante idea Dei

心灵能把事物的形象联系到神的观念。清楚分明地理解自身和自身情感所生的喜悦，若伴有神作原因的观念，便符合爱的定义。命题 17 转到神自身，按完善性的增减解释这里普通意义的爱和恨。

### SPN-108

推论　[`p5towards`](../../chapters/Spinoza.lean#L1197) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-108)

按第一部的基本假设，再设实体的任一属性都规定其本质。若每个形象都可被构想，也能联系到构想它所凭借的事物，那么每个形象都能联系到神。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (image : X ⟶ Prop) (canRefer : X ⟶ X ⟶ Prop), (∀ x, image x ⟶ m.conceivable x) ⟶ (∀ x y, image x ⟶ m.through x y ⟶ canRefer x y) ⟶ ∀ x, image x ⟶ canRefer x m.god
~~~

**范围**　能把形象这样联系起来是心灵的一种能力，在概念依赖之外另行写入。

### SPN-109

推论　[`p5self`](../../chapters/Spinoza.lean#L1204) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-109)

按第一部的基本假设，再设实体的任一属性都规定其本质。每个形象都可被构想，也能联系到构想它所凭借者。清楚分明地理解自身和自己的情感会带来喜悦，还给出一个形象，只要能把这个形象联系到神，就会有神作原因的观念。若爱神恰是喜悦伴有神作原因的观念，那么清楚分明地理解自身和自己的情感就会引向爱神。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (image : X ⟶ Prop) (canRefer : X ⟶ X ⟶ Prop), (∀ x, image x ⟶ m.conceivable x) ⟶ (∀ x y, image x ⟶ m.through x y ⟶ canRefer x y) ⟶ ∀ (self joy cause love : Prop), (self ⟶ joy) ⟶ (self ⟶ ∃ x, image x ∧ (canRefer x m.god ⟶ cause)) ⟶ (love ↔ joy ∧ cause) ⟶ self ⟶ love
~~~

**范围**　从可能联系到实际伴有原因观念须借这个形象的条件。命题 15 另有理解越多、爱越深的比较。

### SPN-110

推论　[`p5transition`](../../chapters/Spinoza.lean#L1215) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-110)

给定神无完善性的增减，喜悦须有增加、悲伤须有减损，普通的爱恨分别要求喜悦和悲伤，则神没有这种爱和恨。

~~~text
∀ (rise fall joy pain ordinaryLove ordinaryHate : Prop), (¬ (rise ∨ fall)) ⟶ (joy ⟶ rise) ⟶ (pain ⟶ fall) ⟶ (ordinaryLove ⟶ joy) ⟶ (ordinaryHate ⟶ pain) ⟶ ¬ ordinaryLove ∧ ¬ ordinaryHate
~~~

**范围**　这里采用以过渡为条件的情感定义。下文理智之爱所涉及的完善性另有说明。

## 身体的持续、回忆与心灵中永恒者

[第五部命题 21–23，参第二部命题 13、17–18 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8174>)

> ejus aliquid remanet, quod aeternum est

想象要把身体的变状当下呈现，记忆有赖于这种活动。斯宾诺莎继而考察在永恒相下表达此身体本质的观念，由该观念属于这心灵的本质，说明心灵中有所永恒。

### SPN-111

推论　[`p5memory`](../../chapters/Spinoza.lean#L1222) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-111)

若想象要求身体在该时刻持续，回忆又要求同时有想象，则在身体持续以外的任一时刻，想象和回忆都不发生。

~~~text
∀ (T : 𝒰) (body images recalls : T ⟶ Prop), (∀ t, images t ⟶ body t) ⟶ (∀ t, recalls t ⟶ images t) ⟶ ∀ t, ¬ body t ⟶ ¬ images t ∧ ¬ recalls t
~~~

**范围**　这里的时间是任意指标，公式也涵盖身体尚未存在的情形。

### SPN-112

推论　[`p5remains`](../../chapters/Spinoza.lean#L1227) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-112)

若有一个凭永恒的必然性来理解的观念表达这个身体的本质，凡表达这一本质的观念都属于此心灵的本质，且凡凭这种必然性来理解的观念都永恒，那么至少有一个属于此心灵本质的观念是永恒的。

~~~text
∀ (I : 𝒰) (expresses inMind necessary eternal : I ⟶ Prop), (∃ i, expresses i ∧ necessary i) ⟶ (∀ i, expresses i ⟶ inMind i) ⟶ (∀ i, necessary i ⟶ eternal i) ⟶ ∃ i, inMind i ∧ eternal i
~~~

**范围**　证明从神的本质来理解这个观念。式中把归属心灵本质和由必然性推至永恒各写成全称前提。结论只须举出一项。

### SPN-113

推论　[`p5duration`](../../chapters/Spinoza.lean#L1235) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-113)

设有一个凭永恒的必然性来理解的观念表达这个身体的本质，凡表达这一本质的观念都属于此心灵的本质，凡凭这种必然性来理解的观念都永恒。若每一时刻回忆都须有同时的想象，想象又须有身体在该时刻持续，那么至少有一个属于此心灵本质的观念是永恒的，且在身体持续以外的任一时刻都无回忆。

~~~text
∀ (I T : 𝒰) (expresses inMind necessary eternal : I ⟶ Prop), (∃ i, expresses i ∧ necessary i) ⟶ (∀ i, expresses i ⟶ inMind i) ⟶ (∀ i, necessary i ⟶ eternal i) ⟶ ∀ (body images recalls : T ⟶ Prop), (∀ t, images t ⟶ body t) ⟶ (∀ t, recalls t ⟶ images t) ⟶ (∃ i, inMind i ∧ eternal i) ∧ (∀ t, ¬ body t ⟶ ¬ recalls t)
~~~

**范围**　永恒说的是观念的性质。关于时刻的全称限定只约束回忆和身体的持续，未给这个观念分配一个在死后延续的时段。

## 第三种认识的对象、满足及其欲求的来源

[第五部命题 24–25、27–28，参第二部命题 40 附释 2、第四部命题 28](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8247>)

> ex ideis adaequatis, sive (per idem Schol.) ex secundo, et tertio cognitionis genere

第三种认识从神的某些属性的充分观念进至对事物本质的充分认识。我们越是这样理解个物，就越理解神。谈到以这种方式认识的欲求从何而来，命题 28 正文举第二种认识，证明谈充分观念时还列了第三种。

### SPN-114

推论　[`p5third`](../../chapters/Spinoza.lean#L1265) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-114)

给定第一部的基本假设和单个属性规定实体本质的条件。再设神可被构想，可构想者的认识价值不高于构想它所凭借者，第三种认识能通达神。若有第三种认识，则它通达神，一切可构想者的认识价值都不高于神。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.reached m.god ∧ ∀ y, m.conceivable y ⟶ p.below y m.god
~~~

**范围**　本条与随后数条共用一组关于第三种认识的假设（P5Path）。这里比较的是对象的认识价值，命题 25 还要用此说明心灵以这种方式理解是它最高的努力和德性。

### SPN-115

推论　[`p5joy`](../../chapters/Spinoza.lean#L1269) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-115)

在第三种认识通达神、可构想者的认识价值都不高于神的条件下，若通达这样一个最高对象就会生出喜悦，第三种认识又使人意识到自身的能力，那么第三种认识带来喜悦和对自身能力的意识。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.joy ∧ p.aware
~~~

**范围**　两项各有来源。原文借情感定义 25 说到内心满足，对满足程度的比较还未进入证明。

### SPN-116

推论　[`p5origin`](../../chapters/Spinoza.lean#L1278) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-116)

若充分观念都属第二种或第三种认识，第一种认识的观念都不充分，且引起直观认识欲求的观念都充分，则任何这样的来源都不属第一种，而属第二种或第三种。若它不属第三种，就属第二种。

~~~text
∀ (I : 𝒰) (first second third adequate leads : I ⟶ Prop), (∀ i, adequate i ⟶ second i ∨ third i) ⟶ (∀ i, first i ⟶ ¬ adequate i) ⟶ (∀ i, leads i ⟶ adequate i) ⟶ ∀ i, leads i ⟶ ¬ first i ∧ (second i ∨ third i) ∧ (¬ third i ⟶ second i)
~~~

**范围**　这条推论给出可能来源的范围。要由第二种认识真正发生这种欲求，还须给出一个能引起它的观念。

## 以神为永恒原因的理智之爱

[第五部命题 30–33 及命题 32 推论，参第一部公理 3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8332>)

> eo delectamur, et quidem concomitante idea Dei, tanquam causa

在永恒相下认识自身与身体，心灵知道自身在神之中并通过神而被构想。由直观认识而有的喜悦因而伴随神作原因的观念。命题 33 由这种认识的永恒性论及从它发生的爱。

### SPN-117

推论　[`p5intellectual`](../../chapters/Spinoza.lean#L1287) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-117)

在第三种认识使人喜悦并意识到自身能力的条件下，若这种认识中的自知使人有神作永恒原因的观念，而理智之爱恰是伴有这一观念的喜悦，则第三种认识既带来理智之爱，也带来神作永恒原因的观念。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.intellectual ∧ p.eternalCause
~~~

**范围**　从自知到原因观念取自对命题 30 的解释，需保留在永恒相下认识的限定。

### SPN-118

推论　[`p5ever`](../../chapters/Spinoza.lean#L1296) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-118)

设第三种认识带来理智之爱，认识活动本身永恒。若在第三种认识和理智之爱兼有时，爱必从认识产生，且凡从永恒者这样产生的也永恒，那么有第三种认识就有理智之爱，且这一爱永恒。

~~~text
∀ (X A E D : 𝒰) (m : P1Lang X A E) (p : P5Path m) (eternal : D ⟶ Prop) (followsFrom : D ⟶ D ⟶ Prop) (knowing loving : D), (eternal knowing) ⟶ (p.third ⟶ p.intellectual ⟶ followsFrom loving knowing) ⟶ (∀ f g, followsFrom f g ⟶ eternal g ⟶ eternal f) ⟶ p.third ⟶ p.intellectual ∧ eternal loving
~~~

**范围**　认识的永恒性在原证先由命题 31 和第一部公理 3 取得，程序把它列为起点。

## 神的自爱就此心灵表达出来

[第五部命题 35–36，参命题 17 推论、32 推论、33 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8391>)

> quatenus per essentiam humanae Mentis, sub specie aeternitatis consideratam, explicari potest

神享有无限完善性，伴随自身作为原因的观念。命题 36 说到人心对神的爱与神的自爱相同时，加上了就人的心灵本质能说明这一爱而言的限定，再说它是无限之爱的一部分。

### SPN-119

推论　[`p5selfLove`](../../chapters/Spinoza.lean#L1306) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-119)

设神的完善性既不增加也不减少。喜悦要求完善性增加，悲伤要求完善性减少，普通的爱要求喜悦，普通的恨要求悲伤。若神具有圆满的完善性和自身作原因的观念，二者兼具又是理智之爱的充要条件，则神有理智之爱，既没有普通的爱，也没有普通的恨。

~~~text
∀ (rise fall joy pain affection hatred : Prop), (¬ (rise ∨ fall)) ⟶ (joy ⟶ rise) ⟶ (pain ⟶ fall) ⟶ (affection ⟶ joy) ⟶ (hatred ⟶ pain) ⟶ ∀ (full reflexive intellectual : Prop), (full) ⟶ (reflexive) ⟶ (intellectual ↔ full ∧ reflexive) ⟶ intellectual ∧ ¬ affection ∧ ¬ hatred
~~~

**范围**　这里以享有完善性为据，命题 35 所说的无限没有另设量度。

### SPN-120

推论　[`p5part`](../../chapters/Spinoza.lean#L1315) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-120)

设第三种认识带来理智之爱和神作永恒原因的观念。若二者兼有时，人心对神的爱就等于神的自爱通过此心灵所作的表达，并且凡通过此心灵表达的爱都是原来整体的一部分，那么在第三种认识下，人心对神的爱既等于神的自爱通过此心灵所作的表达，也是神的自爱的一部分。

~~~text
∀ (X A E D : 𝒰) (m : P1Lang X A E) (p : P5Path m) (human whole : D) (throughMind : D ⟶ D) (partOf : D ⟶ D ⟶ Prop), (p.intellectual ⟶ p.eternalCause ⟶ human = throughMind whole) ⟶ (∀ d, partOf (throughMind d) d) ⟶ p.third ⟶ human = throughMind whole ∧ partOf human whole
~~~

**范围**　所加限制由一个函数表示。部分关系本身允许以整体为其自身的一部分。

### SPN-121

例证　[`p5wholeGap`](../../chapters/Spinoza.lean#L1325) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-121)

在仅有两项的例子里，可以让每一项通过心灵所作的表达都成为该项的一部分，并使第一项恰是第二项通过心灵所作的表达，既是它的一部分，又与它有别。

~~~text
∃ throughMind : 𝔹 ⟶ 𝔹, ∃ partOf : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ x, partOf (throughMind x) x) ∧ ∃ h g, h = throughMind g ∧ partOf h g ∧ h ≠ g
~~~

**范围**　这里把两项通过心灵所作的表达都取成第一项。第一项经限制仍等于自身，第二项经限制则不同于自身。

## 有害情感、死亡恐惧与生活的准则

[第五部命题 38、41，参命题 23、29、37 及第四部命题 22、24、37](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8452>)

> eo minus ipsa ab affectibus, qui mali sunt, patitur, et mortem minus timet

心灵以第二、第三种认识理解的事物越多，留存的部分越大。斯宾诺莎由此说明对死亡的恐惧怎样减弱。命题 41 又回顾第四部，那里判定理性所指的益处时尚未诉诸心灵的永恒。

### SPN-122

推论　[`p5exposure`](../../chapters/Spinoza.lean#L1332) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-122)

若理解越多，留存的部分越大，留存越多，受有害情感的影响越少，受这种影响越少，便越少畏惧死亡，那么任意比较两种情形，理解较多的一方便较少受有害情感影响，也较少畏惧死亡。

~~~text
∀ (D : 𝒰) (knows persists exposed afraid : D ⟶ ℕ), (∀ a b, knows a < knows b ⟶ persists a < persists b) ⟶ (∀ a b, persists a < persists b ⟶ exposed b < exposed a) ⟶ (∀ a b, exposed b < exposed a ⟶ afraid b < afraid a) ⟶ ∀ a b, knows a < knows b ⟶ exposed b < exposed a ∧ afraid b < afraid a
~~~

**范围**　各量用自然数分级，以严格增减来比较。减轻恐惧还用到了第三项关系。

### SPN-123

推论　[`p5priority`](../../chapters/Spinoza.lean#L1342) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-123)

设行动和受动分别由充分与不充分的来源决定，出于德性等同于行动，循理性等同于出于充分观念，德性使人追求自身之利。再设每个人依理性生活都有益于我们。若我们循理性，就愿每一个这样有益于我们的人依理性生活，而愿他这样生活就会愿他获得理解。于是即使不知道心灵永恒，出于德性也会愿人人获得理解。

~~~text
∀ (H : 𝒰) (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue ⟶ interest) ⟶ ∀ (useful seekReason seekUnderstanding : H ⟶ Prop), (∀ b, useful b) ⟶ (∀ b, reason ⟶ useful b ⟶ seekReason b) ⟶ (∀ b, seekReason b ⟶ seekUnderstanding b) ⟶ (m.virtue) ⟶ ∀ knowsEternity : Prop, ¬ knowsEternity ⟶ ∀ b, seekUnderstanding b
~~~

**范围**　证明直接重用第四部的推理，未动用无知这个条件。命题 41 所列虔敬、宗教、刚毅和慷慨在此只取与他人相关的一项后果。

## 至福、德性与节制欲望的能力

[第五部命题 42 及证明前两步，参命题 3 推论、32、36 附释、38](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8576>)

> potestas libidines coërcendi ex ipsa beatitudine oritur

至福在于对神的理智之爱，这种爱归于心灵的活动。命题 42 先借德性的定义说明至福自身就是德性，再由享有这种爱的喜悦说到理解、对情感的力量和节制欲望的能力。

### SPN-124

推论　[`p5blessed`](../../chapters/Spinoza.lean#L1353) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-124)

设第三种认识通向理智之爱，充分观念使心灵行动，行动即德性。若至福等同于理智之爱，这种爱要求第三种认识，而这种认识又有充分性，那么有至福当且仅当有第三种认识，且有至福就能断定这项活动出于德性。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m) (a : P4Motive) (blessed : Prop), (blessed ↔ p.intellectual) ⟶ (p.intellectual ⟶ p.third) ⟶ (p.third ⟶ a.adequate) ⟶ ((blessed ↔ p.third) ∧ (blessed ⟶ a.virtue))
~~~

**范围**　后半是在说明这种活动本身的德性。程序没有从任意德性活动推出至福的前提。

### SPN-125

推论　[`p5control`](../../chapters/Spinoza.lean#L1361) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-125)

设至福等同于理智之爱，理智之爱要求第三种认识，第三种认识有充分性，充分观念使心灵行动，行动即德性。若第三种认识还带来理解，而理解带来节制欲望的能力，那么有至福便有德性，也有节制欲望的能力。

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m) (a : P4Motive) (blessed : Prop), (blessed ↔ p.intellectual) ⟶ (p.intellectual ⟶ p.third) ⟶ (p.third ⟶ a.adequate) ⟶ ∀ (understands canRestrain : Prop), (p.third ⟶ understands) ⟶ (understands ⟶ canRestrain) ⟶ blessed ⟶ a.virtue ∧ canRestrain
~~~

**范围**　从理解到有能力是这里直接添入的一步。下列比较逐项考察理解的对象和能力所及。

### SPN-126

推论　[`p5comparisons`](../../chapters/Spinoza.lean#L1372) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-126)

若心灵越享有对神的理智之爱便理解得越多，理解越多便越能支配情感、越少受有害情感左右，那么凡较多享有这种爱的情形，理解也较多，对情感的力量较大，受有害情感左右较少。

~~~text
∀ (S : 𝒰) (enjoy understand command sufferLess : S ⟶ S ⟶ Prop), (∀ x y, enjoy x y ⟶ understand x y) ⟶ (∀ x y, understand x y ⟶ command x y) ⟶ (∀ x y, understand x y ⟶ sufferLess x y) ⟶ ∀ x y, enjoy x y ⟶ understand x y ∧ command x y ∧ sufferLess x y
~~~

**范围**　三项比较依次见第五部命题 42 证明后半。命题 32 由第三种认识说到喜悦。命题 42 在这里用的「越享有这种爱便理解得越多」另列为前提。

## 对某一情感理解得更深时

[第五部命题 3 推论与命题 42 证明，参命题 32、38](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7737>)

> Affectus igitur eo magis in nostra potestate est

命题 3 推论说，某种情感越为我们所知，它就越在我们能力之内，心灵受它影响也越少。把这一逐项的关系用于命题 42，需要确定增进的理解落在哪些情感上。

### SPN-127

推论　[`p5localPower`](../../chapters/Spinoza.lean#L1388) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-127)

若对每项情感知道得更多就更能掌握它、也更少受它支配，两种情形间至少一项理解加深，指定范围以外均无加深，则有一项指定情感同时出现掌握力增强和受动减少。

~~~text
∀ (S F : 𝒰) (know power suffer : S ⟶ F ⟶ ℕ), (∀ x y f, know x f < know y f ⟶ power x f < power y f ∧ suffer y f < suffer x f) ⟶ ∀ (target : F ⟶ Prop) (u v : S), (∀ f, target f ∨ know v f ≤ know u f) ⟶ (∃ f, know u f < know v f) ⟶ ∃ f, target f ∧ power u f < power v f ∧ suffer v f < suffer u f
~~~

**范围**　把增进限定在所考察的欲望之内，是为取得同一个见证加的条件。

### SPN-128

推论　[`p5measured`](../../chapters/Spinoza.lean#L1401) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-128)

设至福等同于理智之爱，理智之爱要求第三种认识，第三种认识有充分性，充分观念使心灵行动，行动即德性。对任何一种情感，理解得越深，就越能掌握它，也越少受它支配。若在所比较的两种情形间，指定的欲望以外都没有理解上的增进，第三种认识又保证至少有一种情感得到更深的理解，那么至福就带来德性，且对指定范围内至少一种欲望，掌握力增强，受动减少。

~~~text
∀ (X A E S F : 𝒰) (m : P1Lang X A E) (p : P5Path m) (a : P4Motive) (blessed : Prop), (blessed ↔ p.intellectual) ⟶ (p.intellectual ⟶ p.third) ⟶ (p.third ⟶ a.adequate) ⟶ ∀ (know power suffer : S ⟶ F ⟶ ℕ), (∀ x y f, know x f < know y f ⟶ power x f < power y f ∧ suffer y f < suffer x f) ⟶ ∀ (target : F ⟶ Prop) (u v : S), (∀ f, target f ∨ know v f ≤ know u f) ⟶ (p.third ⟶ ∃ f, know u f < know v f) ⟶ blessed ⟶ a.virtue ∧ ∃ f, target f ∧ power u f < power v f ∧ suffer v f < suffer u f
~~~

**范围**　具体落实到哪项欲望取决于理解的增进发生在哪里，比较中仍保留其他欲望。

### SPN-129

反例　[`p5scopeGap`](../../chapters/Spinoza.lean#L1414) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-129)

取两种情形、两种情感，可以使对任一情感的理解加深都伴随对它的掌握力增强、受动减少。从前一情形到后一情形，两项理解都未减退，且至少一项加深。指定范围虽非空，其中却无一项掌握力增强。

~~~text
∃ know power suffer : 𝔹 ⟶ 𝔹 ⟶ ℕ, ∃ target : 𝔹 ⟶ Prop, (∀ x y f, know x f < know y f ⟶ power x f < power y f ∧ suffer y f < suffer x f) ∧ (∀ f, know false f ≤ know true f) ∧ (∃ f, know false f < know true f) ∧ (∃ f, target f) ∧ ¬ (∃ f, target f ∧ power false f < power true f)
~~~

**范围**　例中指定第二项，改善全在第一项。由此可以看清限定改善范围的作用。

## 每一种情感各能达到的抑制

[第四部命题 3、7、15 与第五部命题 42](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5639>)

> fortiorem affectu coërcendo

第四部所说的实际抑制要比较两种力量。下面以自然数刻度考察一种延伸读法，分别让情感的强度和能抑制它的力量变化。

### SPN-130

推论　[`p5finitePower`](../../chapters/Spinoza.lean#L1433) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-130)

若抑制成功要求力量严格大于情感强度，并且给定任何界限都有情感至少这么强，那么每个情形下都有未被抑制的情感，没有同一情形能抑制所有情感。

~~~text
∀ (S F : 𝒰) (power : S ⟶ ℕ) (force : F ⟶ ℕ) (checks : S ⟶ F ⟶ Prop), (∀ s f, checks s f ⟶ force f < power s) ⟶ (∀ n, ∃ f, n ≤ force f) ⟶ (∀ s, ∃ f, ¬ checks s f) ∧ ¬ (∃ s, ∀ f, checks s f)
~~~

**范围**　外因的力量总有更大者是原书起点。这里另假定情感强度本身没有上界。

### SPN-131

例证　[`p5exerciseGap`](../../chapters/Spinoza.lean#L1449) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-131)

可以在自然数级别上规定一种抑制关系，抑制须有严格高于情感强度的力量。力量每升一级就保留已有的抑制，并至少新增一项。每种强度都能在某一级受到抑制，却没有一级能抑制全部。

~~~text
∃ checks : ℕ ⟶ ℕ ⟶ Prop, (∀ s f, checks s f ⟶ f < s) ∧ (∀ s f, checks s f ⟶ checks (s + 1) f) ∧ (∀ s, ∃ f, checks (s + 1) f ∧ ¬ checks s f) ∧ (∀ f, ∃ s, checks s f) ∧ ¬ (∃ s, ∀ f, checks s f)
~~~

**范围**　例中力量只要严格高于强度就足以抑制。对每个强度取高一级即可，所取级别随强度而变。

## 有望保密时的举动

[第三部情感定义 48 后的说明，参第三部命题 56 附释与第五部命题 42](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp5270>)

> Ambitiosus autem, modo speret fore clam

在几类欲求的说明中，斯宾诺莎提到追求声名者也可能戒止过度饮食等行为，若有望不为人所知，便会放纵。他借此交代节制何以表明心灵的力量，以及欲望本身与举动的关系。

### SPN-132

反例　[`p5abstention`](../../chapters/Spinoza.lean#L1463) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-132)

在两人的例子里，凡能自制者，无论是否指望保密都克制。无望保密时两人都克制，有望保密时却有人放纵。单看无望保密时的举动，没有办法对两人都判准是否自制。

~~~text
∃ abstains : 𝔹 ⟶ 𝔹 ⟶ 𝔹, ∃ governs : 𝔹 ⟶ Prop, (∀ x, governs x ⟶ ∀ secret, abstains x secret = true) ∧ (∀ x, abstains x false = true) ∧ (∃ x, abstains x true = false) ∧ ¬ (∃ judge : 𝔹 ⟶ Prop, ∀ x, judge (abstains x false) ↔ governs x)
~~~

**范围**　例中给两人不同的自制状况，并加入自制者在两种场合都克制的规则。材料中的变量是当事人对能否保密的预期。

## 能节制情欲和已经作出的节制

[第五部命题 42，正文与证明末句](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8576>)

> quia affectus coërcuit

说到享有至福时，斯宾诺莎先写能够节制情欲，随后否认已经节制了情感可以解释享有至福。第 133 项追到这份能力，第 134 项另写一份关于解释次序的推论。

### SPN-133

推论　[`p5powerOverAppetites`](../../chapters/Spinoza.lean#L1477) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-133)

沿用第 126 项的三项比较。若在这里较能支配情感且较少受有害情感左右就足以节制情欲，则心灵较多享有对神的理智之爱时，既有较多理解，也有节制情欲的能力。

~~~text
∀ (S : 𝒰) (enjoy understand command sufferLess : S ⟶ S ⟶ Prop) (canRestrain : S ⟶ Prop), (∀ x y, enjoy x y ⟶ understand x y) ⟶ (∀ x y, understand x y ⟶ command x y) ⟶ (∀ x y, understand x y ⟶ sufferLess x y) ⟶ (∀ x y, command x y ⟶ sufferLess x y ⟶ canRestrain x) ⟶ ∀ x y, enjoy x y ⟶ understand x y ∧ canRestrain x
~~~

**范围**　由程度的比较到足以节制，须用到针对所论情欲的条件。这个条件把证明中 atque adeo 接出的推断明列出来。结论只到能力。

### SPN-134

推论　[`p5exerciseAndBlessedness`](../../chapters/Spinoza.lean#L1490) · [分章原文与回译](../../../catalog/texts/Spinoza.md#spn-134)

若享有至福说明节制情欲的能力从何而来，这份能力又说明这一次节制，且这种解释可以传递，而享有至福不能如此解释自身，那么这一次节制可以从享有至福得到说明，反向的解释则不成立。

~~~text
∀ (D : 𝒰) (explains : D ⟶ D ⟶ Prop) (enjoyment capacity act : D), explains enjoyment capacity ⟶ explains capacity act ⟶ (∀ x y z, explains x y ⟶ explains y z ⟶ explains x z) ⟶ ¬ explains enjoyment enjoyment ⟶ explains enjoyment act ∧ ¬ explains act enjoyment
~~~

**范围**　把这一次节制看成该能力的运用，指定解释的传递和不循环，是本项重建所加。斯宾诺莎原句在这里诉诸人节制情感的力量只在于知性。
