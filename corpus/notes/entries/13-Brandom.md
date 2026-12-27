# 布兰顿　逐条核读

[著述与体系](../../systems/Brandom.md) · [总目](../README.md) · [数据](../readings/13-Brandom.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 判断与随判断承担的责任

[导言第 2–4 页，参看第四章第 171–172 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=15>)

> standing obligation to have reasons

布兰顿从塞拉斯读康德说起。判断和有意行动是主体行使自己的权威，也使他负有说出理由的责任。第四章谈断言时进一步说，提出断言就承认，在某些情形下别人可以要求自己举出根据。

### 3760

推论　[`liabilityInAssertion`](../../PhilosophyLean/Brandom.lean#L241)

断言某事就承担相应的承诺。若承担这样的承诺就有某种场合可以正当地向断言者索取理由，他既已断言，便不能说在任何场合都不应问他有什么根据。

~~~text
∀(A, C, S : 𝒰) (asserts, undertakes : A → C → Prop) (proper : S → A → C → Prop) . (∀(a : A) (p : C) . asserts(a,p) ⟶ undertakes(a,p)) ⟶ (∀(a : A) (p : C) . undertakes(a,p) ⟶ (∃(s : S) . proper(s,a,p))) ⟶ (∀(a : A) (p : C) . asserts(a,p) ⟶ undertakes(a,p) ∧ (∃(s : S) . proper(s,a,p)) ∧ ¬(∀(s : S) . ¬proper(s,a,p)))
~~~

**范围**　第 171 页说至少在某些场合。这里记提出要求是否合宜，是否已给出足以支持断言的理由还要另查。

## 观察报告赖以取得内容的推论联系

[导言第 6–7、22–23 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=18>)

> as the conclusion of inferences

布兰顿沿罗蒂的读法，先从知觉经验和推论规则各自要怎样止住理由的后退讲起。塞拉斯考察非推论地取得的报告何以能给别的信念作证。第 6 页明说有通过推论得到的信念参与这种联系。第 23 页括号内说经验至少须彼此有推论联系。

### 3761

推论　[`reportDependsOnConclusion`](../../PhilosophyLean/Brandom.lean#L253)

已有一项有内容的报告。若每一这样的报告都须同某次通过推论取得、当时未起报告作用的信念相联，便能找到该报告所依赖的一项推论结论。把所须联系的信念都限在报告之内就做不到。

~~~text
∀(B : 𝒰) (report, contentful, inferred : B → Prop) (depends : B → B → Prop) (r : B) . report(r) ⟶ contentful(r) ⟶ (∀(b : B) . report(b) ⟶ contentful(b) ⟶ (∃(c : B) . inferred(c) ∧ ¬report(c) ∧ depends(b,c))) ⟶ (∃(c : B) . inferred(c) ∧ depends(r,c) ∧ ¬report(c)) ∧ ¬(∀(b, c : B) . report(b) ⟶ depends(b,c) ⟶ report(c))
~~~

**范围**　这里按一次次实际取得的信念来分。通过推论取得的那个信念，其内容在别的场合仍可有人直接报告。

### 3762

推论　[`roleOfEvidence`](../../PhilosophyLean/Brandom.lean#L264)

能给别的信念作证的经验须有概念内容，有这种内容的经验又须和别的内容有推论联系。完全没有这种联系的经验因而既没有这里所需的内容，也不能给任何判断作证。

~~~text
∀(B : 𝒰) (experience, content : B → Prop) (evidence, inferential : B → B → Prop) . (∀(x, y : B) . evidence(x,y) ⟶ content(x)) ⟶ (∀(x : B) . experience(x) ⟶ content(x) ⟶ (∃(z : B) . z ≠ x ∧ inferential(x,z))) ⟶ (∀(x : B) . experience(x) ⟶ (∀(z : B) . z ≠ x ⟶ ¬inferential(x,z)) ⟶ ¬content(x) ∧ (∀(y : B) . ¬evidence(x,y)))
~~~

**范围**　这一步只用到至少须与别的内容相联。第 6 页再说明其中有信念在该处起推论结论的作用。

### 3767

推论　[`givenCannotProvideBasis`](../../PhilosophyLean/Brandom.lean#L567)

设所取的基础全由报告组成，其中有一项有概念内容。按报告所需的推论联系，它就要依赖某次以推论取得的信念，而这一信念不在这个基础之内。

~~~text
∀(B : 𝒰) (report, content, basis, inferred : B → Prop) (depends : B → B → Prop) . (∃(r : B) . basis(r) ∧ content(r)) ⟶ (∀(r : B) . basis(r) ⟶ report(r)) ⟶ (∀(r : B) . report(r) ⟶ content(r) ⟶ (∃(c : B) . inferred(c) ∧ ¬report(c) ∧ depends(r,c))) ⟶ (∃(r, c : B) . basis(r) ∧ depends(r,c) ∧ inferred(c) ∧ ¬basis(c))
~~~

**范围**　第 22 页所说的自主性要求不用所要解释的东西就能理解基础。这里指明使报告有内容所需的信念何处越出了基础。

## 罗蒂并读塞拉斯与蒯因

[导言第 6–7 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=18>)

> Rorty saw Sellars and Quine

布兰顿先说报告。要有能作证据的内容，报告就已同推论所得的信念发生联系。第 7 页再说分析判断所依赖的意义。蒯因认为连这些意义也依赖极一般的事实。面对经验变化而暂时保住某一句，还得看它在整套信念中起什么作用。

### 3768

推论　[`analyticClaimsAndFact`](../../PhilosophyLean/Brandom.lean#L580)

报告若要有内容就得有推论所得的信念同它相联，故不能把报告的这种依赖限于报告之间。若分析判断的意义又要依赖所说的分析判断以外的事实判断，也就不能把它的依赖限于分析判断之间。

~~~text
∀(B : 𝒰) (report, contentful, inferred, analytic, factual : B → Prop) (depends : B → B → Prop) (r, a : B) . report(r) ⟶ contentful(r) ⟶ analytic(a) ⟶ (∀(b : B) . report(b) ⟶ contentful(b) ⟶ (∃(c : B) . inferred(c) ∧ ¬report(c) ∧ depends(b,c))) ⟶ (∀(b : B) . analytic(b) ⟶ (∃(c : B) . factual(c) ∧ ¬analytic(c) ∧ depends(b,c))) ⟶ ¬(∀(x, y : B) . report(x) ⟶ depends(x,y) ⟶ report(y)) ∧ ¬(∀(x, y : B) . analytic(x) ⟶ depends(x,y) ⟶ analytic(y))
~~~

**范围**　罗蒂并读两个论证，感官所予原要止住前提的后退，分析联系原要止住为推论辩护的后退。前一项依赖承接塞拉斯关于报告的论证，后一项取布兰顿所述蒯因关于意义的主张。

## 三项合在一起才显出的不相容

[导言第 11–12 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=23>)

> a McIntosh apple

塞拉斯先说命题。把「青色的苹果」「成熟的苹果」「麦金托什品种的苹果」说在同一个 A 身上，每次只取两项都说得通。他请人到味觉里找类似情形。布兰顿接着说了自己认为最好的答案。

### 3763

例证　[`appleTriad`](../../PhilosophyLean/Brandom.lean#L357)

照苹果例，三项可以两两合说，不能三项同说。青而熟的就不是麦金托什，青的麦金托什尚未熟，熟的麦金托什已非青色。分头满足三对的苹果必定彼此有别。

~~~text
∀(A : 𝒰) (green, ripe, mc : A → Prop) . (∃(x : A) . green(x) ∧ ripe(x)) ⟶ (∃(x : A) . green(x) ∧ mc(x)) ⟶ (∃(x : A) . ripe(x) ∧ mc(x)) ⟶ ¬(∃(x : A) . green(x) ∧ ripe(x) ∧ mc(x)) ⟶ (∃(a, b, c : A) . green(a) ∧ ripe(a) ∧ ¬mc(a) ∧ green(b) ∧ mc(b) ∧ ¬ripe(b) ∧ ripe(c) ∧ mc(c) ∧ ¬green(c) ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c)
~~~

**范围**　A 收可供这番述谓的苹果。相容按同一对性质有共同实例来读。品种和颜色的关系按所举例子给定。

### 3764

例证　[`drinksInPairs`](../../PhilosophyLean/Brandom.lean#L373)

啤酒配威士忌是 boilermaker，威士忌配七喜是 Seven and Seven，啤酒配七喜是 Shandy。按布兰顿的口味，三种配法都行。给第一种再加七喜，就是他嫌难喝的三样合调。这样就找到了塞拉斯要的三样东西。

~~~text
∀(D : 𝒰) (mix : D → D → D) (likes : D → Prop) (beer, whiskey, sevenUp, boilermaker, sevenAndSeven, shandy : D) . mix(beer,whiskey) = boilermaker ⟶ mix(whiskey,sevenUp) = sevenAndSeven ⟶ mix(beer,sevenUp) = shandy ⟶ likes(boilermaker) ⟶ likes(sevenAndSeven) ⟶ likes(shandy) ⟶ ¬likes(mix(boilermaker,sevenUp)) ⟶ (∃(a, b, c : D) . likes(mix(a,b)) ∧ likes(mix(b,c)) ∧ likes(mix(a,c)) ∧ ¬likes(mix(mix(a,b),c)))
~~~

**范围**　混合写作先调前两样再加第三样。是否合口味取自他的回答，苹果例只提供寻找类似情形的线索。

## 哲学行为主义中的理论说明

[导言第 16–17 页，参看第一章第 59–60 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=28>)

> theoretical vocabulary : observational vocabulary

布兰顿回忆自己和塞拉斯赞同理论实体的实在论。谈心灵和意向的词可以用来解释可观察的行为。是否能用行为词定义这些理论词，是他接着讨论赖尔与达米特时才加进来的要求。

### 3765

推论　[`inferenceOnlyAccess`](../../PhilosophyLean/Brandom.lean#L539)

照琼斯的故事，设想出思想是为了说明可以观察到的行为。取当时一项有理由接受的关于这种思想的判断。若当时只能凭推论为这类判断取得根据，便有一项关于思想的判断虽有根据，却还不是直接报告。这项思想也已有可用来解释的行为。

~~~text
∀(M, B, C : 𝒰) (postulated : M → Prop) (explains : M → B → Prop) (about : C → M → Prop) (entitled, inferred, direct : C → Prop) (thought : M) . postulated(thought) ⟶ (∀(m : M) . postulated(m) ⟶ (∃(b : B) . explains(m,b))) ⟶ (∃(c : C) . about(c,thought) ∧ entitled(c)) ⟶ (∀(c : C) . about(c,thought) ⟶ entitled(c) ⟶ inferred(c)) ⟶ (∀(c : C) . inferred(c) ⟶ ¬direct(c)) ⟶ (∃(b : B) (c : C) . explains(thought,b) ∧ about(c,thought) ∧ entitled(c) ∧ inferred(c) ∧ ¬direct(c))
~~~

**范围**　B 收行为词汇说得出的事实。推论所得和直接报告指这次判断的取得方式。第 60 页明说，思想和感觉印象后来都可观察。

### 3766

概念与条件　[`manifestabilityRequirement`](../../PhilosophyLean/Brandom.lean#L555)

若理论所设的每一项意义，都能用行为词汇写出掌握它的充分必要条件，那么在这套词汇能说出的本领上没有差别的两位说话者，所掌握的这些意义也就一一相同。

~~~text
∀(M, A, B : 𝒰) (postulated : M → Prop) (grasps : A → M → Prop) (canDo : A → B → Prop) . (∀(m : M) . postulated(m) ⟶ (∃(b : B) . ∀(a : A) . grasps(a,m) ↔ canDo(a,b))) ⟶ (∀(a, c : A) . (∀(b : B) . canDo(a,b) ↔ canDo(c,b)) ⟶ (∀(m : M) . postulated(m) ⟶ (grasps(a,m) ↔ grasps(c,m))))
~~~

**范围**　B 指达米特所准用的那套行为词汇能写出的条件，包括组合条件。这一步正反两向都用了定义。布兰顿接受用意义说明语言行为这一目的，对另加的可定义性有异议。

## 类别词与同一性条件

[导言第 27 页，参看第六章第 221–223、226–228、234–235 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=39>)

> criteria of identity and individuation

布兰顿预告第六章的论证。两个类别词若各按不同的条件定出还是不是原来那个东西，就要把这些条件中涉及可能变化的部分也列入同一判断。这个论证影响把日常所说的东西认作科学图景中的东西的方案。

### 3769

推论　[`survivingTheChange`](../../PhilosophyLean/Brandom.lean#L594)

若在同一变化下甲会继续存在、乙会消失，则两者有别。它们对可能变化的持存条件也没有逐项重合。

~~~text
∀(O, C : 𝒰) (survives : O → C → Prop) (a, b : O) . (∃(c : C) . survives(a,c) ∧ ¬survives(b,c)) ⟶ a ≠ b ∧ ¬(∀(c : C) . survives(a,c) ↔ survives(b,c))
~~~

**范围**　将「经此变化仍在」作为同一者可以相互替换的属性。两套类别词须在所说这对对象上真能给出这样的差别。

### 3770

推论　[`referentsOfTheTwoImages`](../../PhilosophyLean/Brandom.lean#L604)

若一项普通描述确实适用于甲，而且由它能推出甲在某种改变后仍然存在，乙却经不起这个改变，那就既能按持存的差别区分两物，也能指出一项适用于甲而不适用于乙的普通描述。

~~~text
∀(O, D, C : 𝒰) (applies : O → D → Prop) (entails : D → C → Prop) (survives : O → C → Prop) (x, y : O) . (∀(o : O) (d : D) (c : C) . applies(o,d) ⟶ entails(d,c) ⟶ survives(o,c)) ⟶ (∃(d : D) (c : C) . applies(x,d) ∧ entails(d,c) ∧ ¬survives(y,c)) ⟶ x ≠ y ∧ (∃(d : D) . applies(x,d) ∧ ¬applies(y,d))
~~~

**范围**　导言预告第六章反对把同一者不可分辨限于非模态性质的理由。此处用到的是一个已经适用的描述及其后果。至于每一种持存差异能否都这样找回去，要看第 228 页的进一步条件。

## 科学是尺度的限定与布兰顿对所指的解释

[第一章第 30–31、56–59、62 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=42>)

> In the dimension of describing and explaining the world

第一章开头并读塞拉斯《经验主义与心灵哲学》两段。第 36 节把认作知识放在能给出理由的关系中。第 41 节说科学是尺度，明限于描述和解释世界。第 59–62 页谈到的最终权威，专指最终自然科学在断言何物实在这一点上的地位。布兰顿把它译成对日常描述词所指的要求，接着要考察这种要求能否成立。

### 3944

概念与条件　[`referenceInTheScientificImage`](../../PhilosophyLean/Brandom.lean#L14)

在布兰顿的解释下，若限定在单称用法，日常图景的词每指到一样东西，最终的自然科学都须能指明它。这就等于说，每个确有所指的日常词都能找到一个科学词同它指向同一对象。若日常词没有所指，就不要求另找一个科学词同它相配。

~~~text
∀(M, S, O : 𝒰) (manifest : M → O → Prop) (scientific : S → O → Prop) . (∀(m : M) (x, y : O) . manifest(m,x) ⟶ manifest(m,y) ⟶ x = y) ⟶ (∀(s : S) (x, y : O) . scientific(s,x) ⟶ scientific(s,y) ⟶ x = y) ⟶ ((∀(m : M) (x : O) . manifest(m,x) ⟶ (∃(s : S) . scientific(s,x))) ↔ (∀(m : M) . (∃(x : O) . manifest(m,x)) ⟶ (∃(s : S) . ∀(x : O) . manifest(m,x) ↔ scientific(s,x))))
~~~

**范围**　两套描述词都限定在单称的用法，科学词项可以是复合的。第 62 页布兰顿把科学在判断何物实在一事上的最终权威解释成这样的同指要求，随即表明自己有异议。

## 理论实体的实在论与「科学是尺度」

[第一章第 59–62 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=73>)

> the converse of instrumentalism

第 59 页所说的工具主义把真正的指称限制在有观察用法的词上。布兰顿赞同塞拉斯，能否直接观察到，关乎认识对象的途径。第 61 页又辨明，承认纯理论词也能指称，还没有许诺把本体论上最后的判断交给科学图景。科学自己的描述中就有不少观察用语。

### 3771

推论　[`realityOfObservables`](../../PhilosophyLean/Brandom.lean#L36)

纯理论词眼下没有观察报告的用法。若凡指到实物的都得是纯理论词，那么没有一件实物能由有观察用法的词指到。若只举出一个真有所指的纯理论词，就已能否定工具主义者的限制，即只有具观察用法的词才有所指。

~~~text
∀(T, O : 𝒰) (refers : T → O → Prop) (reporting, purelyTheoretical : T → Prop) . (∀(t : T) . purelyTheoretical(t) ⟶ ¬reporting(t)) ⟶ ((∀(t : T) (x : O) . refers(t,x) ⟶ purelyTheoretical(t)) ⟶ (∀(x : O) . ¬(∃(t : T) . reporting(t) ∧ refers(t,x)))) ∧ ((∃(t : T) (x : O) . purelyTheoretical(t) ∧ refers(t,x)) ⟶ ¬(∀(t : T) (x : O) . refers(t,x) ⟶ reporting(t)))
~~~

**范围**　第 61 页的前一种限制是布兰顿试举的工具主义的逆命题，他明说塞拉斯不会接受。纯理论词和科学词的范围也不同，科学中自有观察用语。

## 范畴词的主要用途与派生的描述作用

[第一章第 35、57、94 页，参看第五章第 174–175、205–206、215 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=47>)

> corresponding kinds of concepts

第一章第 35 页注 5 说，从用途之分还推不出概念也分成相应的两种。第 94 页点出第五章要论的情形。模态词把推论的规则明说出来，还能在这一用法的基础上描述世界。

### 3772

推论　[`derivativeModalDescription`](../../PhilosophyLean/Brandom.lean#L621)

取一次断言规律的发言。按模态表达主义的解释，发言者认可了从一个描述概念到另一个的推论。按模态实在论的解释，他说的是事物有一种性质便有另一种性质。两种解释若都成立，同一次发言便兼有这两种作用。

~~~text
∀(U, C, F : 𝒰) (assertsLaw, endorses : U → C → C → Prop) (propertyOf : C → F) (saysConsequence : U → F → F → Prop) . (∃(u : U) (p, q : C) . assertsLaw(u,p,q)) ⟶ (∀(u : U) (p, q : C) . assertsLaw(u,p,q) ⟶ endorses(u,p,q)) ⟶ (∀(u : U) (p, q : C) . assertsLaw(u,p,q) ⟶ saysConsequence(u,propertyOf(p),propertyOf(q))) ⟶ (∃(u : U) (p, q : C) . assertsLaw(u,p,q) ∧ endorses(u,p,q) ∧ saysConsequence(u,propertyOf(p),propertyOf(q))) ∧ ¬(∀(u : U) (p, q : C) . endorses(u,p,q) ⟶ ¬saysConsequence(u,propertyOf(p),propertyOf(q)))
~~~

**范围**　第 35 页注 5 说用法之分还不能直接用来划分概念。第 94 页说的派生描述作用，在第 205 至 206 页落实到了这次发言所说的客观联系上。认可推论和断言性质间的后承分别列作前提。

## 牛顿的定律与力、质量两个概念的内容

[第一章第 37–38 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=49>)

> force and mass

布兰顿叙述康德怎样读牛顿。伽利略用几何表达的加速度此前已可理解。力和质量是新引入的概念，离开把它们与加速度联系起来的定律，就不能照旧理解它们。

### 3773

推论　[`givingUpTheNewtonianLaw`](../../PhilosophyLean/Brandom.lean#L637)

若仍按牛顿的意思使用力和质量就得保留 F＝ma 这条定律，放弃定律以后，两词便不能都保留原义。若力的含义依旧，质量的含义就得变，反过来也一样。

~~~text
∀(V : 𝒰) (force, mass, law : V → Prop) (v : V) . (∀(w : V) . force(w) ⟶ mass(w) ⟶ law(w)) ⟶ ¬law(v) ⟶ ¬(force(v) ∧ mass(v)) ∧ (force(v) ⟶ ¬mass(v)) ∧ (mass(v) ⟶ ¬force(v))
~~~

**范围**　force 与 mass 记在一套用法中保留原义。定律参与规定概念内容这一步来自布兰顿对康德的解释，不能靠解方程得出。

### 3948

推论　[`explainingAnAcceleration`](../../PhilosophyLean/Brandom.lean#L646)

给定质量，若质量与两个加速度的乘积相同便有加速度相同，而施力又等于这份质量和所见加速度的乘积，那么这个加速度满足方程，凡满足方程的加速度也都与它相同。

~~~text
∀(F, M, A : 𝒰) (product : M → A → F) (m : M) (f : F) (a : A) . (∀(x, y : A) . product(m,x) = product(m,y) ⟶ x = y) ⟶ f = product(m,a) ⟶ (∃(x : A) . f = product(m,x)) ∧ (∀(y : A) . f = product(m,y) ⟶ y = a)
~~~

**范围**　第 38 页以此说明定律怎样支持解释。可消去给定质量是演算所需的条件。力、质量与加速度分开取值。

## 从贴标签的条件到描述的推论后果

[第一章第 40–45 页，参看第四章第 166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=53>)

> mislabeling

塞拉斯说，描述一个对象也把它放进了蕴涵关系中。布兰顿先细分实际会贴上什么标签、在某种刺激下倾向于贴什么、照用法应当贴什么。再从描述某物时还须会作哪些推论，说明最后一种条件何以仍只讲到了应用的来路。

### 3775

推论　[`errorInLabelling`](../../PhilosophyLean/Brandom.lean#L387)

设实际贴标签的反应表现了相应的倾向。按这份倾向作准，就没有哪次实际反应会算贴错了。若按合宜的用法有过一次误贴，那一次就表明有此倾向仍可能不合宜。

~~~text
∀(S : 𝒰) (applied, disposed, proper : S → Prop) . (∀(x : S) . applied(x) ⟶ disposed(x)) ⟶ (¬(∃(x : S) . applied(x) ∧ ¬disposed(x))) ∧ ((∃(x : S) . applied(x) ∧ ¬proper(x)) ⟶ (∃(x : S) . disposed(x) ∧ ¬proper(x)) ∧ ¬(∀(x : S) . disposed(x) ⟶ proper(x)))
~~~

**范围**　第 41 页分别说实际反应、反应倾向和合宜应用。这里把已经发生的一次误贴作为后半的条件。

### 3776

推论　[`whatAnObjectIsDescribedAs`](../../PhilosophyLean/Brandom.lean#L278)

设用某个概念描述眼前的对象是合宜的。若描述总有通向别的描述的推论后果，这一次又能实行那步推论，就有另一个描述也合于这同一对象。

~~~text
∀(O, C : 𝒰) (applies : C → O → Prop) (follows : C → C → Prop) (description : C → Prop) (p : C) (x : O) . description(p) ⟶ applies(p,x) ⟶ (∀(c : C) . description(c) ⟶ (∃(d : C) . d ≠ c ∧ description(d) ∧ follows(c,d))) ⟶ (∀(c, d : C) . follows(c,d) ⟶ applies(c,x) ⟶ applies(d,x)) ⟶ (∃(q : C) . q ≠ p ∧ description(q) ∧ follows(p,q) ∧ applies(q,x))
~~~

**范围**　取在本次背景下适用的后果。第 42 页特意说明，推出的那个描述本身也可以有观察用法。

### 3777

推论　[`robustnessInExplanation`](../../PhilosophyLean/Brandom.lean#L401)

若每个描述都有据它能够说明的另一个描述，而这一步推论经得起有关的假设，那么在这些假设下能同头一个描述一起成立的判断，也能同后一个描述一起成立。仍取前两项一起成立的那个场合就够了。

~~~text
∀(C, W : 𝒰) (descriptive : C → Prop) (explains : C → C → Prop) (holds : W → C → Prop) (relevant : C → C → W → Prop) . (∀(p : C) . descriptive(p) ⟶ (∃(q : C) . descriptive(q) ∧ explains(p,q))) ⟶ (∀(p, q : C) . explains(p,q) ⟶ (∀(w : W) . relevant(p,q,w) ⟶ holds(w,p) ⟶ holds(w,q))) ⟶ (∀(p : C) . descriptive(p) ⟶ (∃(q : C) . descriptive(q) ∧ explains(p,q) ∧ (∀(r : C) . (∃(w : W) . relevant(p,q,w) ∧ holds(w,p) ∧ holds(w,r)) ⟶ (∃(w : W) . relevant(p,q,w) ∧ holds(w,q) ∧ holds(w,r)))))
~~~

**范围**　第 42 页把「总有经得起虚拟假设的推论」标作塞拉斯另外走的一步。这里联系第 166 页用不相容关系说明后承的办法，考察哪些相容关系可以随之传递，范围限于这一步推论经得起的假设。

## 懂一个概念与会用它作推论

[第一章第 42 页，参看第二章第 113 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=54>)

> The ornithologist

布兰顿说，鸟类学家比自己更熟悉 icterid 和 passerine 这些词所涉及的推论。由此说明实际理解可以有深浅，又从会用这些联系说明为什么不能孤立地掌握一个概念。第二章第 113 页把后一点说回概念的学习。

### 3778

例证　[`ornithologicalUnderstanding`](../../PhilosophyLean/Brandom.lean#L473)

取涉及 icterid 或 passerine 的一项推论，假定鸟类学家会用，布兰顿还不会用。若这类推论总要联系到另一个描述概念，会把这些概念用在推论中又须懂得它们，就能从这一步找出鸟类学家一道掌握的两个不同概念。

~~~text
∀(A, C, I : 𝒰) (involves : C → I → Prop) (canUse : A → I → Prop) (grasps : A → C → Prop) (ornithologist, brandom : A) (icterid, passerine : C) . (∃(p : C) (i : I) . (p = icterid ∨ p = passerine) ∧ involves(p,i) ∧ canUse(ornithologist,i) ∧ ¬canUse(brandom,i)) ⟶ (∀(p : C) (i : I) . involves(p,i) ⟶ (∃(q : C) . q ≠ p ∧ involves(q,i))) ⟶ (∀(a : A) (p : C) (i : I) . involves(p,i) ⟶ canUse(a,i) ⟶ grasps(a,p)) ⟶ (∃(p, q : C) (i : I) . (p = icterid ∨ p = passerine) ∧ q ≠ p ∧ grasps(ornithologist,p) ∧ grasps(ornithologist,q) ∧ involves(p,i) ∧ involves(q,i) ∧ canUse(ornithologist,i) ∧ ¬canUse(brandom,i))
~~~

**范围**　第 42 页说鸟类学家远比布兰顿熟悉这一带的推论。这里用一步推论上的差别来说明掌握概念可以有深浅。

## 用词汇说明运用另一套词汇所须会的事

[第一章第 48–54 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=61>)

> pragmatic metavocabulary

图 1.1 把两条箭头画到实践 P 的两端。用 V′ 能说明 P，实行 P 足以按原义用 V。图 1.2 再从已有本领说到能怎样把它们组合起来。长除法就要把乘法、减法依次接起来做。两项关系在图 1.3 中用到经验描述不可缺少的部分。

### 3947

概念与条件　[`mediatedByPractices`](../../PhilosophyLean/Brandom.lean#L290)

若 V′ 能说明某套实践 P，实行 P 又足以按相应意义使用 V，那么掌握 V′ 中这些说法的人都能说明怎样做足以使用 V。他们所能说明的是同一套足以使用 V 的实践。

~~~text
∀(V, P, A : 𝒰) (specifies : V → P → Prop) (equips : P → V → Prop) (canState : A → P → Prop) (uses : A → V → Prop) (meta, base : V) . (∀(a : A) (p : P) . uses(a,meta) ⟶ specifies(meta,p) ⟶ canState(a,p)) ⟶ (∃(p : P) . specifies(meta,p) ∧ equips(p,base)) ⟶ (∃(p : P) . equips(p,base) ∧ (∀(a : A) . uses(a,meta) ⟶ canState(a,p)))
~~~

**范围**　图 1.1 的虚线把两条实线在 P 处接起来。这里的掌握限于有能力作出有关说明。第 50 页再看照说明实行有什么结果。

### 3780

推论　[`usingWordsAsSpecified`](../../PhilosophyLean/Brandom.lean#L302)

若 V′ 对实践 P 的说明属实，照说明做就是在实行 P，而实行 P 又足以按相应意义使用 V，那么凡照这份说明实行的人，便是在按这个意义使用 V。

~~~text
∀(A, P, V : 𝒰) (specifies, trueOf : V → P → Prop) (enough : P → V → Prop) (follows : A → V → Prop) (exercises : A → P → Prop) (uses : A → V → Prop) (meta, base : V) . (∃(p : P) . specifies(meta,p) ∧ trueOf(meta,p) ∧ enough(p,base)) ⟶ (∀(p : P) (a : A) . specifies(meta,p) ⟶ trueOf(meta,p) ⟶ follows(a,meta) ⟶ exercises(a,p)) ⟶ (∀(p : P) (a : A) . enough(p,base) ⟶ exercises(a,p) ⟶ uses(a,base)) ⟶ (∀(a : A) . follows(a,meta) ⟶ uses(a,base))
~~~

**范围**　trueOf 限定 V′ 中用来说明 P 的那些句子都符合 P。follows 记照所说的做，懂得这些句子本身还没有实行这项实践。

### 3781

例证　[`recombiningAbilities`](../../PhilosophyLean/Brandom.lean#L320)

照给定的长除法步骤，看上一步留下的记录决定下一步做乘法、减法还是写下结果。若每到一步都能实行这三种操作，就可以把给定安排中任意有限的一段接续做下去。

~~~text
∀(S, A : 𝒰) (multiply, subtract, record : A) (next : S → A) (perform : S → A → S) (can : S → A → Prop) . (∀(s : S) . next(s) = multiply ∨ next(s) = subtract ∨ next(s) = record) ⟶ (∀(s : S) . can(s,multiply) ∧ can(s,subtract) ∧ can(s,record)) ⟶ (∀(n : ℕ) (s : S) . canFollow(next,perform,can,n,s))
~~~

**范围**　第 50 页举长除法说明怎样组织已有本领。《在说与做之间》第一讲第 26 页还列出记录结果和依条件选取下一步。这里以安排已给定为前提，证明能够执行其中有限步。

### 3782

推论　[`essentialPartInFigureThree`](../../PhilosophyLean/Brandom.lean#L339)

凡能自立的话语实践都有足以运用经验描述词的本领。若这些本领都包含不可少的一项 r，例如在反事实假设下推论，那么每种自立实践都有 r。若 r 可以展开成使用模态词的本领，模态词又恰能说明 r，这两项关系就在每种自立实践中都找得到。

~~~text
∀(A, P, V : 𝒰) (autonomous : A → Prop) (contains : A → P → Prop) (deploys : P → V → Prop) (necessary, elaborates : P → P → Prop) (specifies : V → P → Prop) (ordinary, modal : V) (r : P) . (∀(a : A) . autonomous(a) ⟶ (∃(p : P) . contains(a,p) ∧ deploys(p,ordinary))) ⟶ (∀(p : P) . deploys(p,ordinary) ⟶ necessary(r,p)) ⟶ (∀(a : A) (p : P) . contains(a,p) ⟶ necessary(r,p) ⟶ contains(a,r)) ⟶ (∃(q : P) . elaborates(r,q) ∧ deploys(q,modal)) ⟶ specifies(modal,r) ⟶ (∀(a : A) . autonomous(a) ⟶ (∃(p, q : P) . contains(a,p) ∧ deploys(p,ordinary) ∧ necessary(r,p) ∧ contains(a,r) ∧ elaborates(r,q) ∧ deploys(q,modal) ∧ specifies(modal,r)))
~~~

**范围**　依第 53–54 页所分的五项关系来写。自立指这一语言游戏可以单独进行。不可少的是作为出发点的那部分本领，并未要求每种实践都已有模态词。

## 从认可一项推论到承诺相应的条件句

[第一章第 51–53 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=63>)

> materially good inferences

布兰顿说明怎样引入条件句。一面从平时怎样推论取得断言这种句子的条件，一面从承认这样的句子回到推论时应持的态度。使用者对哪些推论好仍可能看错，也可能有所不知。

### 3783

概念与条件　[`acknowledgingAConditional`](../../PhilosophyLean/Brandom.lean#L417)

从条件句读回前件 p 和后件 q，照说话人是否认可从 p 到 q 的推论来定是否承诺这句话。这样安排，认可推论便须承诺条件句，承诺条件句也就须认可推论。

~~~text
∀(C, S : 𝒰) (takes : C → C → Prop) (conditional : C → C → S) (antecedent, consequent : S → C) . (∀(p, q : C) . antecedent(conditional(p,q)) = p) ⟶ (∀(p, q : C) . consequent(conditional(p,q)) = q) ⟶ (∃(acknowledge : S → Prop) . (∀(s : S) . acknowledge(s) ↔ takes(antecedent(s),consequent(s))) ∧ (∀(p, q : C) . takes(p,q) ⟶ acknowledge(conditional(p,q))) ∧ (∀(p, q : C) . acknowledge(conditional(p,q)) ⟶ takes(p,q)))
~~~

**范围**　这个做法用到能从新构成的条件句认出原来两个分句。takes 记使用者实际认可的推论，布兰顿明说这种辨别仍可能出错。

### 3784

推论　[`whatTheConditionalExplicates`](../../PhilosophyLean/Brandom.lean#L433)

若遵守条件句的使用规则，每一步认可的推论都能在所承诺的条件句中找到，前件和后件正是这一步所用的两个分句。反过来，从这些条件句读出的每一步也都是所认可的推论。

~~~text
∀(C, S : 𝒰) (takes : C → C → Prop) (conditional : C → C → S) (acknowledge : S → Prop) (antecedent, consequent : S → C) . (∀(p, q : C) . antecedent(conditional(p,q)) = p) ⟶ (∀(p, q : C) . consequent(conditional(p,q)) = q) ⟶ (∀(p, q : C) . takes(p,q) ⟶ acknowledge(conditional(p,q))) ⟶ (∀(p, q : C) . acknowledge(conditional(p,q)) ⟶ takes(p,q)) ⟶ (∀(p, q : C) . takes(p,q) ↔ (∃(s : S) . acknowledge(s) ∧ s = conditional(antecedent(s),consequent(s)) ∧ antecedent(s) = p ∧ consequent(s) = q))
~~~

**范围**　这里只从按条件句的构成方式写出的句子读回分句。第 51 至 53 页用此例说明条件句怎样明说实践中作出的区分。

### 3785

推论　[`errorsInEndorsement`](../../PhilosophyLean/Brandom.lean#L451)

若条件句恰好说出使用者所认可的推论，那么承诺的句子中有推不通的一项，正好对应他认可了不当的推论。应当认可而未见于所承诺的句子中的，也正好对应推得通而他尚未认可的那些步骤。

~~~text
∀(C : 𝒰) (takes, correct : C → C → Prop) (conditional : C → C → C) (acknowledge : C → Prop) . (∀(p, q : C) . acknowledge(conditional(p,q)) ↔ takes(p,q)) ⟶ ((∃(p, q : C) . acknowledge(conditional(p,q)) ∧ ¬correct(p,q)) ↔ (∃(p, q : C) . takes(p,q) ∧ ¬correct(p,q))) ∧ ((∃(p, q : C) . correct(p,q) ∧ ¬acknowledge(conditional(p,q))) ↔ (∃(p, q : C) . correct(p,q) ∧ ¬takes(p,q)))
~~~

**范围**　第 51 页说不要求无误或无所不知。式中另列正确性，分别追查两种偏差，并未断言已经出了这两种错。

## 实质规则对描述概念意义的约束

[第一章第 43–45 页，参看第三章第 143 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=57>)

> constrain

布兰顿在第 45 页辨析塞拉斯所说的 determine。规则可以约束哪些解释合适，也可以强到足以定下唯一的内容。下文又区分懂得这些规则在推论中所起的作用和查明具体有哪些规律。

### 3779

概念与条件　[`constrainingAndSettling`](../../PhilosophyLean/Brandom.lean#L488)

若至少有一种意义可取，且可取的意义都得合于逻辑框架并遵守有关实质规则，违背一条规则就足以排除一种意义。说这些规则还足以在框架内定下意义，恰好等于说，框架内容许的两种解释只要都遵守这些规则，就必定是同一种解释。

~~~text
∀(M, R : 𝒰) (withinLogic, assignable : M → Prop) (required : R → Prop) (respects : M → R → Prop) . (∃(m : M) . assignable(m)) ⟶ (∀(m : M) . assignable(m) ⟶ withinLogic(m) ∧ (∀(r : R) . required(r) ⟶ respects(m,r))) ⟶ (∀(m : M) . (∃(r : R) . required(r) ∧ ¬respects(m,r)) ⟶ ¬assignable(m)) ∧ ((∃(m : M) . assignable(m) ∧ (∀(n : M) . withinLogic(n) ⟶ (∀(r : R) . required(r) ⟶ respects(n,r)) ⟶ n = m)) ↔ (∀(x, y : M) . withinLogic(x) ⟶ withinLogic(y) ⟶ (∀(r : R) . required(r) ⟶ respects(x,r)) ⟶ (∀(r : R) . required(r) ⟶ respects(y,r)) ⟶ x = y))
~~~

**范围**　第 44 页塞拉斯用 determine 说实质规则与描述意义的关系。布兰顿在第 45 页分出「约束」和「定下」两义。前一项排除违反规则的解释，后一项还要求符合规则的解释只剩一个。

### 3786

推论　[`learningWhatFollows`](../../PhilosophyLean/Brandom.lean#L511)

若探究查明一条涉及铜的、先前尚不懂的规律性推论，依塞拉斯把这类推论看作参与规定概念内容的主张，探究后就懂得了一项参与规定「铜」的内容而从前并不懂的联系。

~~~text
∀(C, I : 𝒰) (involves : C → I → Prop) (learned, lawful, before, after : I → Prop) (articulates : I → C → Prop) (copper : C) . (∃(i : I) . involves(copper,i) ∧ learned(i) ∧ ¬before(i)) ⟶ (∀(i : I) . learned(i) ⟶ lawful(i) ∧ after(i)) ⟶ (∀(c : C) (i : I) . involves(c,i) ⟶ lawful(i) ⟶ articulates(i,c)) ⟶ (∃(i : I) . articulates(i,copper) ∧ after(i) ∧ ¬before(i)) ∧ ¬(∀(i : I) . articulates(i,copper) ⟶ (after(i) ⟶ before(i)))
~~~

**范围**　第 45 页举铜、温度和质量。这里取的是在解释中起作用的推论，且以查明规律为条件。所学到的是对这个概念多懂得一项推论后果。

## 掌握范畴概念所需的本领

[第一章第 38–39、45、54–55 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=67>)

> empirical descriptive vocabularies

第 39 页讨论康德所说的先天性，第 55 页用条件句和模态词重说这一点。随便会用哪套经验描述，已经会做运用这些词所须做的事，欠缺的可能只是字眼。这一说法还容许说话人从未作过某个特定的判断。

### 3787

推论　[`whatIsAlreadyImplicit`](../../PhilosophyLean/Brandom.lean#L526)

模态词的使用规则若只调用任何一套经验描述都离不开的本领，那么说话者无论会用的是哪一套经验描述词，都已具备这些规则要调用的本领。

~~~text
∀(A, V, P : 𝒰) (uses : A → V → Prop) (empirical : V → Prop) (essential, required : V → P → Prop) (has : A → P → Prop) (modal : V) . (∀(a : A) (v : V) (p : P) . uses(a,v) ⟶ essential(v,p) ⟶ has(a,p)) ⟶ (∀(v : V) (p : P) . empirical(v) ⟶ required(modal,p) ⟶ essential(v,p)) ⟶ (∀(a : A) . (∃(v : V) . empirical(v) ∧ uses(a,v)) ⟶ (∀(p : P) . required(modal,p) ⟶ has(a,p)))
~~~

**范围**　这里逐项看模态词的应用条件和后果所需的本领。第 55 页还容许这位说话者并没有学会那些模态词本身。

### 3774

推论　[`noParticularJudgment`](../../PhilosophyLean/Brandom.lean#L656)

假定作经验判断就具有掌握范畴概念所需的本领。对于某个指定的判断，若有人作了经验判断而没有作这一个，就能指出他虽有这份本领却没作这个判断。因此这个判断并非取得本领必经的一步。

~~~text
∀(A, J : 𝒰) (judges : A → J → Prop) (prepared : A → Prop) (j : J) . (∀(a : A) . (∃(p : J) . judges(a,p)) ⟶ prepared(a)) ⟶ (∃(a : A) (k : J) . judges(a,k) ∧ ¬judges(a,j)) ⟶ (∃(a : A) . prepared(a) ∧ ¬judges(a,j)) ∧ ¬(∀(a : A) . prepared(a) ⟶ judges(a,j))
~~~

**范围**　第 39、55 页说不必预先断定任何特定的经验命题。这里把存在作其他判断而未作这一判断的人单列出来。

## 说明科学图景的语言依靠哪些实践

[第一章第 57–58、91 页，参看第四章第 171 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=70>)

> autonomous discursive practice

第 58 页指出，科学图景本身只用描述和解释，自立的话语实践还须有规范性的成分。第 91 页注 57 再限定，非有不可的是规范词所明说的那些现象，未必已有人把它们说成规范句。

### 3788

推论　[`practicalNormsOfScience`](../../PhilosophyLean/Brandom.lean#L669)

能自立的话语实践总有描述性的断言。发言者既有承诺，就有可以正当向他索取理由的场合。若只取科学图景明说的描述和解释，不把这样索取理由何以合宜也当作规范说出来，就没有哪种自立实践的这些规范能全在科学图景中明说。

~~~text
∀(P, A, C, S : 𝒰) (autonomous : P → Prop) (descriptive : C → Prop) (asserts, undertakes : P → A → C → Prop) (proper, explicitInScientificImage : P → S → A → C → Prop) . (∀(d : P) . autonomous(d) ⟶ (∃(a : A) (p : C) . descriptive(p) ∧ asserts(d,a,p))) ⟶ (∀(d : P) (a : A) (p : C) . asserts(d,a,p) ⟶ undertakes(d,a,p)) ⟶ (∀(d : P) (a : A) (p : C) . undertakes(d,a,p) ⟶ (∃(s : S) . proper(d,s,a,p))) ⟶ (∀(d : P) (s : S) (a : A) (p : C) . proper(d,s,a,p) ⟶ ¬explicitInScientificImage(d,s,a,p)) ⟶ (∀(d : P) . autonomous(d) ⟶ (∃(a : A) (p : C) (s : S) . descriptive(p) ∧ asserts(d,a,p) ∧ undertakes(d,a,p) ∧ proper(d,s,a,p) ∧ ¬explicitInScientificImage(d,s,a,p))) ∧ ¬(∃(d : P) . autonomous(d) ∧ (∀(s : S) (a : A) (p : C) . proper(d,s,a,p) ⟶ explicitInScientificImage(d,s,a,p)))
~~~

**范围**　将第 171 页的断言责任用于第 58 页的论点。科学家在实践中一样可以追问和辩护。第 91 页注 57 限定，自立实践必有规范词所明说的现象，未必已有明说它们的词。

## 从轨道扰动到望远镜中的冥王星

[第一章第 59–61 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=72>)

> perturbations in the orbit of Neptune

布兰顿以冥王星说明塞拉斯所说的理论对象和可观察对象之分。按他叙述的发现经过，起初凭海王星轨道的扰动推断，后来可以把望远镜对准算出的位置去看。变化的是认识这颗星的途径。

### 3789

例证　[`observingPluto`](../../PhilosophyLean/Brandom.lean#L694)

按布兰顿的叙述，起初从海王星轨道的扰动推知冥王星，当时已经能够指称它。后来有了观察报告的用法，所指仍是同一颗星。前一次指称不符合工具主义所加的限制，后一次指称也不符合第 61 页试举的逆命题。

~~~text
∀(T, O : 𝒰) (refers : T → O → Prop) (inferredFromOrbitOf : T → O → O → Prop) (reportingUse : T → Prop) (early, later : T) (pluto, neptune : O) . refers(early,pluto) ⟶ inferredFromOrbitOf(early,pluto,neptune) ⟶ ¬reportingUse(early) ⟶ reportingUse(later) ⟶ refers(later,pluto) ⟶ (∃(x : O) . refers(early,x) ∧ inferredFromOrbitOf(early,x,neptune) ∧ ¬reportingUse(early) ∧ reportingUse(later) ∧ refers(later,x)) ∧ early ≠ later ∧ ¬(∀(t : T) (x : O) . refers(t,x) ⟶ reportingUse(t)) ∧ ¬(∀(t : T) (x : O) . refers(t,x) ⟶ ¬reportingUse(t))
~~~

**范围**　t 记处在某个认识阶段的词项，reportingUse 记当时已经有观察用法。所指相同按原例给出。这里没有独立考证天文学上的发现经过。

## 迪伦和齐默尔曼两个名字在句子里的位置

[第一章第 63–64 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=76>)

> referentially opaque

第 63 页例 1 把两名同指写成同一式。例 2 与例 3 都说从来没人怀疑一件事，所说的事又关涉人们对一首歌的作者的信念。只把第二处作者的名字换掉，原来的推论就有了问题。第 64 页例 5 给出可以换名的场合。

### 3790

例证　[`dylanBelowSixFeet`](../../PhilosophyLean/Brandom.lean#L709)

若「鲍勃·迪伦」与「鲍勃·齐默尔曼」同指，「身高不到六英尺」用于前者为真当且仅当用于后者为真。凡已经分析为关于所指对象的谓词也都容许这样的代换。

~~~text
∀(N, O : 𝒰) (denotes : N → O) (belowSixFeet : O → Prop) (dylan, zimmerman : N) . denotes(dylan) = denotes(zimmerman) ⟶ ((belowSixFeet(denotes(dylan)) ↔ belowSixFeet(denotes(zimmerman))) ∧ (∀(p : O → Prop) . p(denotes(dylan)) ⟶ p(denotes(zimmerman))))
~~~

**范围**　例 5 用来说明透明的语境。并不需要知道迪伦实际有多高。把句框写成关于所指对象的谓词，已经作了一项语义判断。

### 3791

概念与条件　[`doubtsAboutTheSongwriter`](../../PhilosophyLean/Brandom.lean#L720)

用 doubts 记录某人在某时怀疑「凡相信前一名下的人写了《Blowing in the Wind》的，也相信后一名下的人写了它」。若两名同指，例 2 又成立，只要曾有人怀疑例 3 内的概括，整个例 4 就不能单靠第二个名字的所指决定真假。

~~~text
∀(N, O, A, T : 𝒰) (denotes : N → O) (doubts : A → T → N → N → Prop) (dylan, zimmerman : N) . denotes(dylan) = denotes(zimmerman) ⟶ (∀(a : A) (t : T) . ¬doubts(a,t,dylan,dylan)) ⟶ ((∃(a : A) (t : T) . doubts(a,t,dylan,zimmerman)) ⟶ ¬(∃(p : O → Prop) . ∀(n : N) . p(denotes(n)) ↔ (∀(a : A) (t : T) . ¬doubts(a,t,dylan,n))))
~~~

**范围**　原文断定例 3 不从例 1、2 推出。这里说明怀疑如何使换名失效，把发生过这一次怀疑列为条件。

## 说铁块重一公斤、影子正圆和狮子睡得浅

[第一章第 66–68 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=79>)

> Some moderate stimulus

布兰顿把第 66 页例 6 至 9 逐一展开为虚拟条件。说铁块质量一公斤，就要承认一牛顿的力会使它产生一米每二次方秒的加速度。说影子正圆，同它相交的直线就只能在边界上交出一点或两点。浅睡的狮子经不起某种适度的刺激。第二块漆是红的，在标准条件下显红，在绿光下却会显棕色。用这些词描述当前情形，也就对情形变了会怎样作了承诺。

### 3792

例证　[`boundaryOfTheShadow`](../../PhilosophyLean/Brandom.lean#L734)

若影子正圆，便没有一条同它相交的直线会在边界上交出三点。反过来，只要能作出一条同影子相交的直线，它与边界相交的点既不是一个也不是两个，就足以否定原来的描述。

~~~text
∀(O, L : 𝒰) (circular : O → Prop) (cuts : L → O → Prop) (intersections : L → O → ℕ) (shadow : O) . (∀(x : O) (l : L) . circular(x) ⟶ cuts(l,x) ⟶ intersections(l,x) = 1 ∨ intersections(l,x) = 2) ⟶ (circular(shadow) ⟶ ¬(∃(l : L) . cuts(l,shadow) ∧ intersections(l,shadow) = 3)) ∧ ((∃(l : L) . cuts(l,shadow) ∧ intersections(l,shadow) ≠ 1 ∧ intersections(l,shadow) ≠ 2) ⟶ ¬circular(shadow))
~~~

**范围**　例 7′ 把作出这条直线会怎样列作正圆的必要条件。交点数指假如作出相应直线所会有的数目。

### 3793

推论　[`wakingTheLion`](../../PhilosophyLean/Brandom.lean#L751)

若所有适度的刺激都唤不醒狮子，就不能说它睡得浅。若仍说它睡得浅，又知道强光不会唤醒它，就得承认还有别的适度刺激会奏效。

~~~text
∀(O, S : 𝒰) (lightSleep : O → Prop) (moderate : S → Prop) (wouldWake : S → O → Prop) (lion : O) (brightLight : S) . (∀(x : O) . lightSleep(x) ⟶ (∃(s : S) . moderate(s) ∧ wouldWake(s,x))) ⟶ ((∀(s : S) . moderate(s) ⟶ ¬wouldWake(s,lion)) ⟶ ¬lightSleep(lion)) ∧ (lightSleep(lion) ⟶ ¬wouldWake(brightLight,lion) ⟶ (∃(s : S) . s ≠ brightLight ∧ moderate(s) ∧ wouldWake(s,lion)))
~~~

**范围**　例 8′ 举出响声、强光和摇晃。它只要求有某种适度的刺激能唤醒狮子。强光无效是用来说明这个量词的假设。

## 非红与具有原物所缺全部性质的对象

[第一章第 68–70 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=81>)

> nonred is the converse of red

第 69 页以非红说明可以取性质的矛盾项。若照样为一个对象取反项，就须把原物缺少的性质集于同一个对象。质量和同一性的例子都显示这组性质本身可以互相抵触。

### 3794

推论　[`incompatibleOmissions`](../../PhilosophyLean/Brandom.lean#L768)

原物既没有某性质，又没有另一与它不相容的性质，就没有对象能恰具原物所缺的全部性质。

~~~text
∀(O, P : 𝒰) (has : O → P → Prop) (a : O) (p, q : P) . ¬has(a,p) ⟶ ¬has(a,q) ⟶ (∀(x : O) . has(x,p) ⟶ ¬has(x,q)) ⟶ ¬(∃(b : O) . ∀(r : P) . has(b,r) ↔ ¬has(a,r))
~~~

**范围**　反证用的是每项缺失都要补齐这一向。能否兼具两种性质，关系到它们能否归给同一个对象。

### 3795

例证　[`fiveAndTenKilograms`](../../PhilosophyLean/Brandom.lean#L777)

同一物在同一场合的质量取值唯一。一公斤的物体既非五公斤又非十公斤，若有反项，它就得同时重五公斤和十公斤。仅看以整公斤标出的质量就已排除反项。

~~~text
∀(O : 𝒰) (weighs : O → ℕ → Prop) (a : O) . (∀(x : O) (n, m : ℕ) . weighs(x,n) ⟶ weighs(x,m) ⟶ n = m) ⟶ weighs(a,1) ⟶ ¬(∃(b : O) . ∀(n : ℕ) . weighs(b,n) ↔ ¬weighs(a,n))
~~~

**范围**　第 69 页从一族性质里抽出三种。质量关系允许有些对象的质量没有整公斤的读数。

### 3949

例证　[`identicalWithBoth`](../../PhilosophyLean/Brandom.lean#L788)

甲、乙、丙两两不同。若另有一物恰好同甲所不同的一切对象相同，它就要同乙也同丙相同，从而推出乙丙相同。

~~~text
∀(O : 𝒰) (a, b, c : O) . a ≠ b ⟶ a ≠ c ⟶ b ≠ c ⟶ ¬(∃(d : O) . ∀(x : O) . d = x ↔ a ≠ x)
~~~

**范围**　这里的性质只取「与某物相同」。有这三物便足以使反项的要求落空。

## 事先服过解毒剂这一附加前提

[第一章第 71–73 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=84>)

> an antidote to that substance

例 10 说吃下有毒物质会受害。例 11 把已用相应解毒剂写进前件，后件改为不会受害。布兰顿用这两句说明实质推论的非单调性，并说明「其他条件相同」可以用来承认这种限制。

### 3796

推论　[`takingAnAntidote`](../../PhilosophyLean/Brandom.lean#L810)

接受例 10、11，又要求在已经服过相应解毒剂的情形下不能同时推出受害与不受害。若一概准许给前件添条件，就会在已用解毒剂的前件下仍推出受害，撞上例 11。

~~~text
∀(W : 𝒰) (ingests, antidote, harmed : W → Prop) (would : (W → Prop) → (W → Prop) → Prop) . would(ingests,harmed) ⟶ would((λ(w : W) . ingests(w) ∧ antidote(w)),(λ(w : W) . ¬harmed(w))) ⟶ (would((λ(w : W) . ingests(w) ∧ antidote(w)),harmed) ⟶ ¬would((λ(w : W) . ingests(w) ∧ antidote(w)),(λ(w : W) . ¬harmed(w)))) ⟶ ¬(∀(p, q, r : W → Prop) . would(p,q) ⟶ would((λ(w : W) . p(w) ∧ r(w)),q))
~~~

**范围**　这里把 would 当作认可相应虚拟条件句。第 72 页明说可同时接受 10 和 11。两句前件不同。

## 倾向和通常可观察的性质

[第一章第 71、73–74 页，参看第二章第 101–103 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=85>)

> I can see that the cup is fragile

例 12 至 14 举了杯子易碎、对方生气、水果尝来有毒。说一项性质涉及假如条件改变会怎样，仍可以说眼下就看得出这种性质。布兰顿在下一页又提到受过训练的考古学家能直接辨认陶片属于哪种文化。

### 3797

例证　[`seeingThatTheCupIsFragile`](../../PhilosophyLean/Brandom.lean#L797)

若懂得「易碎」的人能够凭眼看可靠地报告杯子易碎，照布兰顿提出的观察条件，易碎便可以观察到。一个说倾向的概念由此也有了观察的用法。

~~~text
∀(A, C : 𝒰) (canReport, reliable, understands : A → C → Prop) (observable, dispositional : C → Prop) (fragile : C) . dispositional(fragile) ⟶ (∃(a : A) . canReport(a,fragile) ∧ reliable(a,fragile) ∧ understands(a,fragile)) ⟶ (∀(a : A) (p : C) . canReport(a,p) ⟶ reliable(a,p) ⟶ understands(a,p) ⟶ observable(p)) ⟶ observable(fragile) ∧ (∃(p : C) . dispositional(p) ∧ observable(p)) ∧ ¬(∀(p : C) . observable(p) ⟶ ¬dispositional(p))
~~~

**范围**　例 12 的报告仍可能出错。canReport 记无需先作推论的反应，understands 记使用这项概念所须掌握的推论。这里以已有这种报告本领为条件。

## 一人乘机往返与按任期指称某人

[第一章第 74–76 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=87>)

> between Pittsburgh and Boston

布兰顿从匹兹堡飞去波士顿再飞回来，航空公司把他算作两名旅客。他又设想自己从未坐过飞机。例 20 至 22 换用奥巴马的名字和第 44 任美国总统这个摹状词，两者按人计数，职衔随情形选出不同的人。

### 3798

例证　[`bobWithoutAFlight`](../../PhilosophyLean/Brandom.lean#L821)

按从未乘机的假设，鲍勃还在，去程和回程的旅客都不在。由此可分别排除两名旅客同鲍勃的严格同一。再依航空公司的计数，这两名旅客也不能同时与任何同一物相等。

~~~text
∀(O, C : 𝒰) (remains : O → C → Prop) (bob, outward, homeward : O) (neverFlew : C) . remains(bob,neverFlew) ⟶ ¬remains(outward,neverFlew) ⟶ ¬remains(homeward,neverFlew) ⟶ outward ≠ homeward ⟶ bob ≠ outward ∧ bob ≠ homeward ∧ ¬(∃(x : O) . outward = x ∧ homeward = x)
~~~

**范围**　末一步只用了例 19 的两名旅客有别。分别判断例 17 和 18 要用到布兰顿所说的模态性质。

### 3799

例证　[`obamaAndThePresident`](../../PhilosophyLean/Brandom.lean#L833)

采用例 20 至 22 的条件，实际的第 44 任总统奥巴马赢过选举。若有一种情形奥巴马一次选举也没赢，而该情形下的第 44 任总统赢过，那么那里的职衔就指向别人。固定实际任职者来谈，他在那里没有赢过。

~~~text
∀(W, P : 𝒰) (president : W → P) (won : W → P → Prop) (actual : W) (obama : P) . president(actual) = obama ⟶ (∀(w : W) . won(w,president(w))) ⟶ (∃(w : W) . ¬won(w,obama)) ⟶ won(actual,obama) ∧ (∃(w : W) . president(w) ≠ obama ∧ ¬won(w,president(actual)))
~~~

**范围**　president 随情形取值。这里依原文把「第 44 任总统赢过选举」作为考察范围内的条件。例 23 对克利夫兰的任次标注有误，本式只用此前三个例子。

## 类别词的同一性判准和换名许可

[第一章第 74–77、85 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=89>)

> criteria of identity and individuation

小猫和猫有不同的适用条件，却能沿用同一只猫的判准。人和按航段计的旅客还会在持存条件上分开。第 77 页保留一种可能的异议，即把有模态含义的谓词再分，考察哪些落在同一式准许替换的范围内。

### 3800

例证　[`kittenAsTheSameCat`](../../PhilosophyLean/Brandom.lean#L846)

对还幼小的两次所见，「同一只小猫」沿用「同一只猫」的判准。若第二次所见同后来所见又是同一只猫，就可从第一次一直认到后来。

~~~text
∀(A : 𝒰) (kitten : A → Prop) (sameKitten, sameCat : A → A → Prop) . (∀(x, y : A) . kitten(x) ⟶ kitten(y) ⟶ (sameKitten(x,y) ↔ sameCat(x,y))) ⟶ (∀(x, y, z : A) . sameCat(x,y) ⟶ sameCat(y,z) ⟶ sameCat(x,z)) ⟶ (∀(x, y, z : A) . kitten(x) ⟶ kitten(y) ⟶ sameKitten(x,y) ⟶ sameCat(y,z) ⟶ sameCat(x,z))
~~~

**范围**　最后一次所见未必仍是小猫。把跨时的同一只猫关系写为可传递，沿用第 74 页例 15 的读法。

### 3801

概念与条件　[`whichModalPredicatesPermitSubstitution`](../../PhilosophyLean/Brandom.lean#L856)

若某谓词用于前一项成立、用于后一项不成立，且这种用法容许同指代换，便可否定同指。坚持同指者就得把每个这样的谓词排在可替换的范围以外。

~~~text
∀(N, O, P : 𝒰) (ref : N → O) (applies : P → N → Prop) (transparent : P → Prop) (a, b : N) . (∀(p : P) (s, t : N) . transparent(p) ⟶ ref(s) = ref(t) ⟶ applies(p,s) ⟶ applies(p,t)) ⟶ (∀(p : P) . applies(p,a) ⟶ ¬applies(p,b) ⟶ (transparent(p) ⟶ ref(a) ≠ ref(b)) ∧ (ref(a) = ref(b) ⟶ ¬transparent(p)))
~~~

**范围**　第 77 页提出的一种异议恰在这范围上。模态性质普遍参与描述以后，还得为进一步的划分给出根据。

## 小提琴与部件之和

[第一章第 62、77–80 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=90>)

> spatial rearrangement of their parts

说某物仍是一把小提琴，需要说乐器的使用和它在音乐实践中的功能。各部分原封不动地换了位置，部分之和照旧，小提琴却可能不复存在。布兰顿随后把这一论证同更广的主张分开，后者还涉及用物理词汇详述排列能否保全相应的虚拟条件。

### 3802

推论　[`violinAndScientificCandidates`](../../PhilosophyLean/Brandom.lean#L868)

若用科学词项能指明的候选者没有一个与这把小提琴的持存条件全都相合，每个候选者便都同琴有别。既然日常的「这把琴」确有所指，科学图景就未能包括日常用语的全部所指。

~~~text
∀(M, S, O, C : 𝒰) (manifest : M → O → Prop) (science : S → O → Prop) (remains : O → C → Prop) (violin : M) (v : O) . manifest(violin,v) ⟶ (∀(s : S) (x : O) . science(s,x) ⟶ ¬(∀(c : C) . remains(x,c) ↔ remains(v,c))) ⟶ (∀(s : S) (x : O) . science(s,x) ⟶ x ≠ v) ∧ ¬(∀(x : O) . (∃(m : M) . manifest(m,x)) ⟶ (∃(s : S) . science(s,x)))
~~~

**范围**　第 62 页的同指解释在这里受检验。把小提琴同部件之和分开，只处理了其中一个候选者。须另证为何穷尽科学词汇仍得不出相同的持存条件。

### 3803

例证　[`movingTheViolinParts`](../../PhilosophyLean/Brandom.lean#L886)

部件之和不因换位而变。若有一种换位会毁掉小提琴，部件之和就与琴有别，还能指出两者持存有别的那个变化。

~~~text
∀(O, C : 𝒰) (remains : O → C → Prop) (rearranges : C → Prop) (violin, sum : O) . (∀(c : C) . rearranges(c) ⟶ remains(sum,c)) ⟶ (∃(c : C) . rearranges(c) ∧ ¬remains(violin,c)) ⟶ sum ≠ violin ∧ (∃(c : C) . remains(sum,c) ∧ ¬remains(violin,c))
~~~

**范围**　用第 77 页列举的乐器落实第 78 页的论证。这里保留下来的是同一批部分之和，不能照搬到规定了各部分排列的构造上。

## 想象自己走进隔壁房间

[第一章第 82–83 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=95>)

> I can imagine almost any result

第 82 页例 24 说隔壁桌上有个暂时没人看的番茄。例 25 描写我若走去看会见到什么。布兰顿接续塞拉斯《现象主义》的论证，把前件也改成「仿佛走进去看」。光靠想象就可满足这样的前件，想象到的结果却未必有那个橙红色的圆凸面。

### 3805

例证　[`seeingTheTomato`](../../PhilosophyLean/Brandom.lean#L927)

就番茄仍在、观察条件正常的场合说，走进去看会见到橙红色的圆凸面。若可以想象自己在看而没见到它，就有了仿佛在看却没有走去看的情形。改写后的前件也保不住后件了。

~~~text
∀(C : 𝒰) (goAndLook, seemsToLook, imagines, orangeBulge : C → Prop) . (∀(c : C) . goAndLook(c) ⟶ orangeBulge(c)) ⟶ (∃(c : C) . imagines(c) ∧ seemsToLook(c) ∧ ¬orangeBulge(c)) ⟶ (∃(c : C) . seemsToLook(c) ∧ ¬goAndLook(c)) ∧ ¬(∀(c : C) . seemsToLook(c) ⟶ orangeBulge(c))
~~~

**范围**　量词的范围纳入第 83 页所说的想象情形。例 25 仍是有条件的预期，实际没人去看也可以谈这一预期。

### 3807

概念与条件　[`selectingBySenseContents`](../../PhilosophyLean/Brandom.lean#L938)

在过去按例 25 所说的条件走去看番茄的经验中挑出感觉样式。对每个入选的样式，都找得到一次随即见到橙红色圆凸面的观察。要给「有这种感觉样式就会见到圆凸面」举出反例，恰好要能把其中一次观察同另一场合配起来。两次前件的感觉样式相同，另一次却没有在规定的条件下看番茄，也没见到圆凸面。

~~~text
∀(C, F : 𝒰) (pattern : C → F) (past, looksAtTomato, orangeBulge : C → Prop) (selected : F → Prop) . (∀(f : F) . selected(f) ↔ (∃(a : C) . past(a) ∧ looksAtTomato(a) ∧ pattern(a) = f)) ⟶ (∀(a : C) . looksAtTomato(a) ⟶ orangeBulge(a)) ⟶ (∀(f : F) . selected(f) ⟶ (∃(a : C) . past(a) ∧ pattern(a) = f ∧ orangeBulge(a))) ∧ ((∃(c : C) . selected(pattern(c)) ∧ ¬orangeBulge(c)) ↔ (∃(a, c : C) . past(a) ∧ looksAtTomato(a) ∧ orangeBulge(a) ∧ pattern(a) = pattern(c) ∧ ¬looksAtTomato(c) ∧ ¬orangeBulge(c)))
~~~

**范围**　塞拉斯说，挑选时已经用到观察者和特定物体之间的知觉关系。这里把布兰顿的番茄例代入，分清以往用来挑选的场合和把入选样式用作前件后要涵盖的场合。给定一组样式，还得查它们能否在别的场合重现。

## 日常描述词换成变项后留下的多种实现

[第一章第 80–81、84–87 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=96>)

> purely numerical realizers

第 80 至 81 页借戴维·刘易斯的办法，试将「人」所起的功能同发挥这一功能的神经系统联系起来。第 84 页指出，若消去全部日常描述词，纯形式的结构常有多重实现。保留因果角色，又会在规定条件时用回日常的类别词。

### 3804

概念与条件　[`multipleExactRealizers`](../../PhilosophyLean/Brandom.lean#L898)

把各处已经填入的值一齐照某种办法改动。若这样的改动能保全每条留下的形式要求，又确实改动了至少一处的值，便构造出了另一个实现。这些要求定不下唯一的实现者。

~~~text
∀(V, O, R : 𝒰) (holds : (V → O) → R → Prop) (a : V → O) (move : O → O) . (∀(r : R) . holds(a,r)) ⟶ (∀(b : V → O) (r : R) . holds(b,r) ⟶ holds((λ(v : V) . move(b(v))),r)) ⟶ (∃(v : V) . move(a(v)) ≠ a(v)) ⟶ (∃(b : V → O) . (∀(r : R) . holds(b,r)) ∧ (∃(v : V) . b(v) ≠ a(v))) ∧ ¬(∃(x : V → O) . ∀(y : V → O) . (∀(r : R) . holds(y,r)) ↔ y = x)
~~~

**范围**　第 84 页举数值模型和对物理对象另作拼凑的模型。这里取原有实现完全满足形式要求的情形。究竟存在哪些保全结构的改动，还须依具体的结构来说明。

### 3806

推论　[`antecedentsStillUseSortals`](../../PhilosophyLean/Brandom.lean#L913)

只要有一条解释所需的条件句，怎样充分表述它都得在前件中用到日常类别词，便不能既保全所需条件句，又从前件中消尽这些词。

~~~text
∀(T, C, V : 𝒰) (needed : C → Prop) (covers : T → C → Prop) (antecedent : T → C → V → Prop) (ordinary : V → Prop) . (∃(c : C) . needed(c) ∧ (∀(t : T) . covers(t,c) ⟶ (∃(v : V) . ordinary(v) ∧ antecedent(t,c,v)))) ⟶ ¬(∃(t : T) . (∀(c : C) . needed(c) ⟶ covers(t,c)) ∧ (∀(c : C) (v : V) . antecedent(t,c,v) ⟶ ¬ordinary(v)))
~~~

**范围**　布兰顿用类别词的个体化作用支持这一前提。第 86 页借普特南的方榫和威尔逊的工程实例说明，相似的依赖也见于不同科学层次之间。

## 用语用元词汇说明另一套词的用法

[第一章第 49–50、89–91、93–96 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=106>)

> hierarchy of pragmatic metavocabularies

布兰顿以塞拉斯早期的纯粹语用学来说明自己的表达主义自然主义。模态词和规范词的用法可以从经验描述活动中发展出来，又能把这种活动所需的本领明说出来。他还容许再用它们说明别的词怎样使用。

### 3808

推论　[`explicatingFurtherUses`](../../PhilosophyLean/Brandom.lean#L960)

从经验描述活动发展出来、又明说其中所含本领的词汇，可以进入语用元语言。若用它说明一项实践，而这项实践足以运用下一套词汇，依布兰顿的建议，那套词汇也可以取用。给出多少步这样的说明，就可以逐步取用沿途的每一套词汇。

~~~text
∀(V, P : 𝒰) (descriptive, admissible : V → Prop) (elaborated, explicates : V → V → Prop) (specifies : V → P → Prop) (enough : P → V → Prop) (base : V) (levels : ℕ → V) (n : ℕ) . descriptive(base) ⟶ elaborated(levels(0),base) ⟶ explicates(levels(0),base) ⟶ (∀(v, b : V) . descriptive(b) ⟶ elaborated(v,b) ⟶ explicates(v,b) ⟶ admissible(v)) ⟶ (∀(u, v : V) (p : P) . admissible(u) ⟶ specifies(u,p) ⟶ enough(p,v) ⟶ admissible(v)) ⟶ (∀(k : ℕ) . k < n ⟶ (∃(p : P) . specifies(levels(k),p) ∧ enough(p,levels(k + 1)))) ⟶ (∀(k : ℕ) . k ≤ n ⟶ admissible(levels(k)))
~~~

**范围**　每一步都得像图 1.1 那样指出实践，说明这套实践怎样得到说明，又足以运用哪套词。归纳只走到实际给出了这两项关系的那一层。

## 罗蒂设想的疼痛自陈与脑部检查

[第一章第 91–93 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=105>)

> sincere first-person avowals

布兰顿先用数词说明主体自然主义关心怎样教人计数、计算，继而转述罗蒂关于疼痛的设想。社群可以赋予某些诚实的第一人称自陈以特殊权威，后来也可能在某些场合准许用脑部检查结果推翻自陈。

### 3809

例证　[`defeasibilityOfPainAvowals`](../../PhilosophyLean/Brandom.lean#L981)

原先有一类诚实的疼痛自陈享有特殊权威，社群不许用其他证据推翻。后来若有一次获准以脑部检查结果推翻这类自陈，就能指出前后处理不同的同一项证据，也就不能再说这些自陈一律不可纠正。

~~~text
∀(A, E : 𝒰) (sincerePain, privileged : A → Prop) (cerebralEvidence, formerlyOverrides, nowOverrides : A → E → Prop) . (∀(a : A) (e : E) . sincerePain(a) ⟶ privileged(a) ⟶ ¬formerlyOverrides(a,e)) ⟶ (∃(a : A) (e : E) . sincerePain(a) ∧ privileged(a) ∧ cerebralEvidence(a,e) ∧ nowOverrides(a,e)) ⟶ (∃(a : A) (e : E) . sincerePain(a) ∧ privileged(a) ∧ cerebralEvidence(a,e) ∧ ¬formerlyOverrides(a,e) ∧ nowOverrides(a,e)) ∧ ¬(∀(a : A) (e : E) . sincerePain(a) ⟶ privileged(a) ⟶ ¬nowOverrides(a,e))
~~~

**范围**　privileged 指原先获此权威的那类自陈。罗蒂设想改变的是可用什么作反证的做法，这里没有据检查结果判定自陈者究竟疼不疼。

## 鹦鹉喊「这是红的」和观察者报告颜色

[第二章第 100–103、107、116 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=113>)

> red-discriminating parrot

布兰顿从两者共有的可靠辨别反应说起。鹦鹉的叫声可以给旁人作证。观察者还懂得从猩红可说到红，从红可说到有颜色，同一处的红又同绿相斥。第 102 至 103 页接着区分认可一项内容和这项内容在推论中的位置。

### 3810

推论　[`answerableForTheRedClaim`](../../PhilosophyLean/Brandom.lean#L52)

观察者直接报告「这是红的」，就认可了这项内容。凭他所掌握的推论，「这是红的」现在可以用来支持「这有颜色」。别人也可以要求他为红色判断举证，从猩红到红的推论就给出了一种可能的辩护。

~~~text
∀(A, C : 𝒰) (reports, endorses, answerable : A → C → Prop) (supports, offersReason : A → C → C → Prop) (red, scarlet, colored : C) (observer : A) . (∀(a : A) (p : C) . reports(a,p) ⟶ endorses(a,p)) ⟶ (∀(a : A) (p : C) . endorses(a,p) ⟶ answerable(a,p)) ⟶ (∀(a : A) (p, q : C) . endorses(a,p) ⟶ supports(a,p,q) ⟶ offersReason(a,p,q)) ⟶ reports(observer,red) ⟶ supports(observer,scarlet,red) ⟶ supports(observer,red,colored) ⟶ endorses(observer,red) ∧ offersReason(observer,red,colored) ∧ (answerable(observer,red) ∧ (∃(r : C) . supports(observer,r,red)))
~~~

**范围**　offersReason 记这次报告已可为另一判断提供理由。能认出猩红可作理由，尚未断定眼前的红东西就是猩红的。第 116 页还举了援引自己的可靠性的辩护。

### 3811

例证　[`parrotAndRedObserver`](../../PhilosophyLean/Brandom.lean#L66)

依这里对「红」的说明，能报告红色就须会从红推到有颜色。观察者掌握了这一步，鹦鹉却没有。即使鹦鹉发出「这是红的」的条件同观察者相同，鹦鹉也还不会报告红色。

~~~text
∀(A, S, C : 𝒰) (uttersRed : A → S → Prop) (takesToFollow : A → C → C → Prop) (canReport : A → C → Prop) (red, colored : C) (parrot, observer : A) . (∀(s : S) . uttersRed(parrot,s) ↔ uttersRed(observer,s)) ⟶ (∀(a : A) . canReport(a,red) ⟶ takesToFollow(a,red,colored)) ⟶ canReport(observer,red) ⟶ ¬takesToFollow(parrot,red,colored) ⟶ takesToFollow(observer,red,colored) ∧ ¬canReport(parrot,red) ∧ (∃(a, b : A) . (∀(s : S) . uttersRed(a,s) ↔ uttersRed(b,s)) ∧ canReport(a,red) ∧ ¬canReport(b,red))
~~~

**范围**　取第 102 页列举的一项推论为这类报告所需的本领。旁人是否凭鹦鹉的叫声判断有红物在场，另须看旁人怎样使用这项证据。

## 「看起来绿」所表露的倾向

[第二章第 102–103、107–108 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=120>)

> they are not ways of saying

第 107 页讲约翰发现自己在电灯下容易认错。他先说自己有心把领带叫作绿的，又交代为什么没有这样说。后来他学会了说「看起来绿」。第 108 页指出，这样仍然表露出说绿的倾向，可是已经没有作出关于这个倾向的报告。

### 3945

概念与条件　[`evincingWithoutReporting`](../../PhilosophyLean/Brandom.lean#L79)

报告一项内容就要认可这项内容。「看起来绿」表露了说绿的倾向，既未认可绿，也未就「我有这样说的倾向」作出承诺。照这个用法，这一句虽表露了倾向，却没有报告颜色，也没有报告这种倾向。

~~~text
∀(U, C : 𝒰) (endorses, reports, evincesDispositionTo : U → C → Prop) (looksGreen : U → Prop) (disposedTo : C → C) (green : C) . (∀(u : U) (p : C) . reports(u,p) ⟶ endorses(u,p)) ⟶ (∀(u : U) . looksGreen(u) ⟶ evincesDispositionTo(u,green) ∧ ¬endorses(u,green) ∧ ¬endorses(u,disposedTo(green))) ⟶ (∀(u : U) . looksGreen(u) ⟶ evincesDispositionTo(u,green) ∧ ¬reports(u,green) ∧ ¬reports(u,disposedTo(green)))
~~~

**范围**　u 只取这次发言。disposedTo(green) 是说话者把说绿的倾向归给自己的判断。第 107 页先出现过这样的自述，第 108 页说「看起来绿」这句话本身已经省去了它。

## 作出报告的经过与报告内容的推论用法

[第二章第 103–105、114 页，参看第三章第 124–125 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=116>)

> the particular acts

一次报告可以直接由所见引起。使它成为报告的，又包括其中概念可用为推论的前提和结论。布兰顿指出，塞拉斯甚至容许语言里每个概念都可用于观察。这样仍少不了推论。

### 3812

推论　[`directlyElicitedJudgments`](../../PhilosophyLean/Brandom.lean#L998)

取一次观察报告。若它直接受引发，内容又能作结论也能作前提，这项判断便虽非推得，却既能受其他判断支持，也能给其他判断作证。这种实践至少容许推论。

~~~text
∀(A, C : 𝒰) (content : A → C) (observation, derived : A → Prop) (follows : C → C → Prop) . (∃(a : A) . observation(a)) ⟶ (∀(a : A) . observation(a) ⟶ ¬derived(a)) ⟶ (∀(a : A) . observation(a) ⟶ (∃(p, q : C) . follows(p,content(a)) ∧ follows(content(a),q))) ⟶ (∃(a : A) (p, q : C) . observation(a) ∧ ¬derived(a) ∧ follows(p,content(a)) ∧ follows(content(a),q)) ∧ ¬(∀(p, q : C) . ¬follows(p,q))
~~~

**范围**　derived 说发言怎样发生，follows 说内容之间的联系。没有接着往下推，也可以具有后一种联系。

### 3813

推论　[`conceptsWithBothUses`](../../PhilosophyLean/Brandom.lean#L1011)

设这门语言已有概念用例。若每个概念都有合宜的非推论用法，这种用法又要求同一概念也有推论用法，便没有只靠推论才能应用的概念，却能取出同一概念的两次不同运用，分别由观察和推论得来。

~~~text
∀(C, U : 𝒰) (applies, direct, inferred : C → U → Prop) . (∃(c : C) . ∃(u : U) . applies(c,u)) ⟶ (∀(c : C) . ∃(u : U) . applies(c,u) ∧ direct(c,u) ∧ ¬inferred(c,u)) ⟶ (∀(c : C) (u : U) . applies(c,u) ⟶ direct(c,u) ⟶ (∃(v : U) . applies(c,v) ∧ inferred(c,v))) ⟶ ¬(∃(c : C) . ∀(u : U) . applies(c,u) ⟶ inferred(c,u)) ∧ (∃(c : C) (u, v : U) . applies(c,u) ∧ direct(c,u) ∧ applies(c,v) ∧ inferred(c,v) ∧ u ≠ v)
~~~

**范围**　applies 只收合宜用法。这里沿用第 104 至 105 页容许的一种语言情形，区分牵涉推论和牵涉纯理论词。

## 领带从店里的电灯下拿到日光下

[第二章第 105–109 页，参看第三章第 126 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=119>)

> John in the tie shop

领带店的约翰平时会用「绿」和「蓝」。装了电灯以后，他在店里看着绿的领带，拿到室外再看却往往是蓝的。他可以借助日光下的复查、旁人的判断以及对变色条件的了解，辨认店内照明造成的偏差。

### 3814

概念与条件　[`withholdingAnAvailableClaim`](../../PhilosophyLean/Brandom.lean#L1109)

若会说「看起来绿」包含能暂缓认可「是绿的」，而能作这种保留又要求会作原来的判断，那么会用「看起来绿」的人，既会作「是绿的」的判断，也能暂缓认可它。这层依赖对每一项放进「看起来」的判断都成立。

~~~text
∀(A, C : 𝒰) (usesLooks, canJudge, canWithhold : A → C → Prop) . (∀(a : A) (p : C) . usesLooks(a,p) ⟶ canWithhold(a,p)) ⟶ (∀(a : A) (p : C) . canWithhold(a,p) ⟶ canJudge(a,p)) ⟶ (∀(a : A) (p : C) . usesLooks(a,p) ⟶ canJudge(a,p) ∧ canWithhold(a,p)) ∧ (∀(a : A) . (∃(p : C) . usesLooks(a,p)) ⟶ (∃(p : C) . usesLooks(a,p) ∧ canJudge(a,p)))
~~~

**范围**　用到塞拉斯对这套实践的分析。第 106 页明说，领带店的故事本身没有证明所有人都只能按这一次序学会两种说法。

### 3815

例证　[`blueTieInElectricLight`](../../PhilosophyLean/Brandom.lean#L1047)

约翰在电灯下说绿，日光下复查确认为蓝。若从这两处中的一处移到另一处，领带的蓝色没有改变，而在同一处呈单一蓝色就不属绿色，便能认出它在电灯下也还是蓝的。不能一概由约翰说绿便断定实物是绿的。

~~~text
∀(T, L : 𝒰) (callsGreen, blue, green : T → L → Prop) (tie : T) (lamp, daylight : L) . callsGreen(tie,lamp) ⟶ blue(tie,daylight) ⟶ (blue(tie,daylight) ⟶ blue(tie,lamp)) ⟶ (∀(t : T) (l : L) . blue(t,l) ⟶ ¬green(t,l)) ⟶ blue(tie,lamp) ∧ ¬green(tie,lamp) ∧ ¬(∀(t : T) (l : L) . callsGreen(t,l) ⟶ green(t,l))
~~~

**范围**　blue、green 说领带的实色，callsGreen 记约翰最初的反应。只采信这一次复查，保留原文对平常可靠性的限定。

### 3816

概念与条件　[`noFurtherEndorsementToWithhold`](../../PhilosophyLean/Brandom.lean#L1029)

先从原判断承担的内容中撤下辖域内的部分。原已承担而在辖域外的留下，辖域内的撤去。再照原范围做一次，留下的逐项不变。

~~~text
∀(U, C : 𝒰) (committed : U → C → Prop) (looks : U → (C → Prop) → U) (u : U) (scope : C → Prop) . (∀(v : U) (s : C → Prop) (p : C) . committed(looks(v,s),p) ↔ committed(v,p) ∧ ¬s(p)) ⟶ (∀(p : C) . committed(looks(looks(u,scope),scope),p) ↔ committed(looks(u,scope),p)) ∧ (∀(p : C) . scope(p) ⟶ ¬committed(looks(u,scope),p)) ∧ (∀(p : C) . ¬scope(p) ⟶ (committed(looks(u,scope),p) ↔ committed(u,p)))
~~~

**范围**　looks 表把「看起来」加在所给的范围内。第 108 页用已经没有余下的承诺可撤来说明重复这层话的效果。这里比较说话者还承担什么，下一组苹果例再改变辖域。

## 红苹果三句话中「看起来」的辖域

[第二章第 108–110 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=121>)

> The apple over there looks red

第 109 页三句可以表露同一种反应倾向。说「那边的苹果是红的」，苹果的存在和红色都承担了。说「那边的苹果看起来红」，只保留存在。说「看起来那边有个红苹果」，保留意见的范围越过了整句。看三句各与哪一种否认冲突，就可辨出差别。

### 3817

推论　[`noEvidenceFromAnEmptyCommitment`](../../PhilosophyLean/Brandom.lean#L1060)

若原判断每一项内容都在暂缓认可的范围内，这次发话就没有留下被错误认可的内容，也没有留下可拿来支持其他判断的前提。

~~~text
∀(C : 𝒰) (claim, withheld, falsehood : C → Prop) (supports : C → C → Prop) . (∀(p : C) . claim(p) ⟶ withheld(p)) ⟶ ¬(∃(p : C) . claim(p) ∧ ¬withheld(p) ∧ falsehood(p)) ∧ ¬(∃(p, q : C) . claim(p) ∧ ¬withheld(p) ∧ supports(p,q))
~~~

**范围**　第 109 页谈到的无误和不能奠基来自同一步。须留意整句都在辖域内这一条件。

### 3818

例证　[`denyingTheAppleAndDenyingRed`](../../PhilosophyLean/Brandom.lean#L1074)

「那苹果是红的」承担了有苹果和有红物两项。把「看起来」只加在红上，再把它放宽到包括有苹果，两次都暂缓认可辖域内的内容。否认有苹果便同前两句冲突，否认有红东西只同第一句冲突。

~~~text
∀(U, C : 𝒰) (committed, conflicts : U → C → Prop) (looks : U → (C → Prop) → U) (deny : C → C) (apple, red : C) (plain : U) . apple ≠ red ⟶ committed(plain,apple) ⟶ committed(plain,red) ⟶ (∀(u : U) (s : C → Prop) (p : C) . committed(looks(u,s),p) ↔ committed(u,p) ∧ ¬s(p)) ⟶ (∀(u : U) (p : C) . conflicts(u,deny(p)) ↔ committed(u,p)) ⟶ (∃(second, third : U) . second = looks(plain,(λ(p : C) . p = red)) ∧ third = looks(plain,(λ(p : C) . p = red ∨ p = apple)) ∧ (conflicts(plain,deny(apple)) ∧ conflicts(second,deny(apple)) ∧ ¬conflicts(third,deny(apple))) ∧ (conflicts(plain,deny(red)) ∧ ¬conflicts(second,deny(red)) ∧ ¬conflicts(third,deny(red))))
~~~

**范围**　apple 记那边有苹果，red 记那边有红东西。这里只检查第 110 页的两项否认。否认一句话同发言冲突，按该发言承担这句话来算。

## 苹果看起来红，却说不上是哪一种红

[第二章第 110 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=122>)

> any specific shade of red

谈一个确定的有色个体，可以追问它是哪种色调。谈看起来怎样，判断可以停在红这一级。多边形的例子也一样，轮廓看起来有许多边，观察者未必肯说它看起来有一百一十九条边。

### 3819

概念与条件　[`redWithoutAShade`](../../PhilosophyLean/Brandom.lean#L1096)

苹果看起来红，却不显任何一种特定的红。若据此引入一个红的内在个体，而凡红的个体都有特定色调，就有一种色调为这个体所有，却没有在苹果看起来怎样这件事上显出来。

~~~text
∀(O, S : 𝒰) (redParticular : O → Prop) (hasShade : O → S → Prop) (looksShade : S → Prop) (looksRed : Prop) . looksRed ⟶ (∀(s : S) . ¬looksShade(s)) ⟶ (∀(x : O) . redParticular(x) ⟶ (∃(s : S) . hasShade(x,s))) ⟶ (looksRed ⟶ (∃(x : O) . redParticular(x))) ⟶ (∃(x : O) (s : S) . redParticular(x) ∧ hasShade(x,s) ∧ ¬looksShade(s))
~~~

**范围**　从显红推到心里有个红的个体，只用到了感觉材料说给出的推论方向。第 110 页要求这种学说说明个体所具有的确定性何以没有在外观上显出来。

## 从学会说「绿」到承担发言的后果

[第二章第 111–113 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=125>)

> grasping just one concept

孩子要学会从绿说到有颜色，还得懂得不能就此说红。布兰顿把推论本领同社群对这项本领的承认联系起来。他明说塞拉斯在《经验主义与心灵哲学》里没有直接回答掌握到何种程度才算数，继而借签字还贷作比。

### 3820

推论　[`otherConceptsNeeded`](../../PhilosophyLean/Brandom.lean#L1122)

若概念的推论用法总要牵涉另一概念，而且掌握前者也得掌握这一步所需的后者，便不可能只掌握孤零零的一个概念。

~~~text
∀(C : 𝒰) (grasp : C → Prop) (needs : C → C → Prop) . (∀(p : C) . grasp(p) ⟶ (∃(q : C) . needs(p,q) ∧ p ≠ q)) ⟶ (∀(p, q : C) . grasp(p) ⟶ needs(p,q) ⟶ grasp(q)) ⟶ ¬(∃(p : C) . ∀(q : C) . grasp(q) ↔ q = p)
~~~

**范围**　从第 113 页「许多概念」的主张里只取出至少另有一项。第 112 页用从绿到有颜色说明这种联系怎样训练得来。

### 3821

例证　[`signingForThirtyYears`](../../PhilosophyLean/Brandom.lean#L1135)

照布兰顿所举的银行惯例，签字者须被承认为能够承担这项义务，签字才使他按月欠下约定的钱。让十七岁和二十二岁的两位依相同条款签字，只有后者被这样承认。于是每一期都只有他因此负有还款义务，即使前者更懂这三十年的承诺。

~~~text
∀(A, P : 𝒰) (understandsBetter : A → A → Prop) (signs, recognized : A → Prop) (scheduled : P → Prop) (liable : A → P → Prop) (seventeen, twentyTwo : A) . (∃(p : P) . scheduled(p)) ⟶ (∀(a : A) (p : P) . scheduled(p) ⟶ (liable(a,p) ↔ signs(a) ∧ recognized(a))) ⟶ signs(seventeen) ⟶ signs(twentyTwo) ⟶ understandsBetter(seventeen,twentyTwo) ⟶ ¬recognized(seventeen) ⟶ recognized(twentyTwo) ⟶ (∀(p : P) . scheduled(p) ⟶ liable(twentyTwo,p) ∧ ¬liable(seventeen,p)) ∧ (∃(a, b : A) (p : P) . signs(a) ∧ signs(b) ∧ understandsBetter(a,b) ∧ scheduled(p) ∧ liable(b,p) ∧ ¬liable(a,p))
~~~

**范围**　liable 只记这次签字带来的还款义务。布兰顿借此类比社群把发言当作可据以要求说话者负责的承诺。两份约定取同样的还款日程，年龄只取原文两人。

## 物理学家看见粒子，受追问时指出弯钩形雾迹

[第二章第 114–116 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=127>)

> hooked vapor trails

按书中例子，粒子、云室中的雾迹和视网膜像相继出现。受过训练的物理学家可以直接报出 μ 介子（原文称 mu meson）。要替报告辩护，又能指给别人看雾迹。判断说的是粒子还是雾迹，关系到从中能推出什么。

### 3822

例证　[`muMesonAndHookedTrail`](../../PhilosophyLean/Brandom.lean#L1169)

物理学家直接报告有 μ 介子。由「这是 μ 介子」可推得「它远比手指小」，由「这是弯钩形雾迹」却推不出这一点。因此报告的内容同雾迹报告有别。虽能引雾迹作理由，原来的报告仍是直接引起的。

~~~text
∀(C, A : 𝒰) (content : A → C) (derived : A → Prop) (justifies : C → C → Prop) (entailsMuchSmallerThanFinger : C → Prop) (meson, trail : C) (report : A) . content(report) = meson ⟶ ¬derived(report) ⟶ justifies(trail,meson) ⟶ entailsMuchSmallerThanFinger(meson) ⟶ ¬entailsMuchSmallerThanFinger(trail) ⟶ content(report) ≠ trail ∧ (∃(p : C) . justifies(p,content(report)) ∧ ¬derived(report)) ∧ ¬(∀(a : A) . (∃(p : C) . justifies(p,content(a))) ⟶ derived(a))
~~~

**范围**　大小谓词说从采用的概念能推出什么。用雾迹为粒子报告作辩护须有合适的观察条件，原报告的取得方式则由例子给出。

## 学用颜色词、学看云室与听懂别人的话

[第二章第 112、115–118 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=129>)

> local independence of the two components

学说颜色时可以先有可靠辨别，再学会其推论用法。学看云室时也能先懂推论，后来练成直接报告。布兰顿把这种分别取得限于特定概念。交谈本身就得能够当场听懂对方的一些话。

### 3823

例证　[`learningGreenAndSeeingMesons`](../../PhilosophyLean/Brandom.lean#L1153)

初学者先会见绿说绿，后来懂得「绿」的推论用法。物理学家先会用 μ 介子的概念作推论，后来学会直接观察到这种粒子。若各自原有的本领也保留下来，就有两种取得观察本领的经过，两项能力中的任何一项都可以先有。

~~~text
∀(L, C, T : 𝒰) (responds, grasps : T → L → C → Prop) (novice, physicist : L) (green, meson : C) (early, trained : T) . responds(early,novice,green) ⟶ ¬grasps(early,novice,green) ⟶ grasps(early,physicist,meson) ⟶ ¬responds(early,physicist,meson) ⟶ (responds(early,novice,green) ⟶ responds(trained,novice,green)) ⟶ (grasps(early,physicist,meson) ⟶ grasps(trained,physicist,meson)) ⟶ grasps(trained,novice,green) ⟶ responds(trained,physicist,meson) ⟶ (∃(l : L) (c : C) . responds(early,l,c) ∧ ¬grasps(early,l,c) ∧ responds(trained,l,c) ∧ grasps(trained,l,c)) ∧ (∃(l : L) (c : C) . grasps(early,l,c) ∧ ¬responds(early,l,c) ∧ grasps(trained,l,c) ∧ responds(trained,l,c))
~~~

**范围**　responds 专指有关的非推论辨别反应。第 117 页说这种分别取得限于个别概念。两次学习不必同时进行，early、trained 分别说各人自己受训前后。

### 3824

推论　[`hearingAnInterlocutor`](../../PhilosophyLean/Brandom.lean#L1184)

若交谈要求至少能听懂对方说的某句话，这样的听懂又是直接引发而有概念内容的，交谈者就有至少一个可以直接运用的概念。他会用的概念不会全是纯理论的。

~~~text
∀(L, C : 𝒰) (converses : L → Prop) (hearsAsSaid, direct, grasps : L → C → Prop) . (∀(l : L) . converses(l) ⟶ (∃(p : C) . hearsAsSaid(l,p))) ⟶ (∀(l : L) (p : C) . hearsAsSaid(l,p) ⟶ direct(l,p) ∧ grasps(l,p)) ⟶ (∀(l : L) . converses(l) ⟶ (∃(p : C) . direct(l,p) ∧ grasps(l,p)) ∧ ¬(∀(p : C) . grasps(l,p) ⟶ ¬direct(l,p)))
~~~

**范围**　第 118 页还容许某一局部如纯数学在推论上相对隔离。整体需要非推论入口，尚未给每个概念找出通向这个入口的推论链。

## 陶片贴上托尔特克和阿兹特克的标签

[第二章第 118–119 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=131>)

> terms ‘ping’ and ‘pong’

章末换成布兰顿自己的设想。他或许能受训，把托尔特克陶片一律归进叫 ping 的那堆，把阿兹特克陶片归进叫 pong 的那堆。若两个声音同别的表达式毫无推论联系，按吩咐改喊原来的族名，也还缺少概念的用法。

### 3825

例证　[`sortingThePotsherds`](../../PhilosophyLean/Brandom.lean#L1196)

若分堆准确，改叫「托尔特克」和「阿兹特克」后仍按原堆分，改称后的两项分类依旧准确。若这些叫法仍未进入推论，而掌握概念必须会用它作推论，两个概念就仍未掌握。

~~~text
∀(S, N : 𝒰) (pile, renamed : S → N → Prop) (toltec, aztec : S → Prop) (engages, grasp : N → Prop) (ping, pong, toltecName, aztecName : N) . (∀(s : S) . (pile(s,ping) ↔ toltec(s)) ∧ (pile(s,pong) ↔ aztec(s))) ⟶ (∀(s : S) . (renamed(s,toltecName) ↔ pile(s,ping)) ∧ (renamed(s,aztecName) ↔ pile(s,pong))) ⟶ (∀(n : N) . grasp(n) ⟶ engages(n)) ⟶ ¬engages(toltecName) ⟶ ¬engages(aztecName) ⟶ (∀(s : S) . (renamed(s,toltecName) ↔ toltec(s)) ∧ (renamed(s,aztecName) ↔ aztec(s))) ∧ ¬grasp(toltecName) ∧ ¬grasp(aztecName)
~~~

**范围**　逐片分对是第 119 页设想的训练结果。布兰顿对是否也能照此辨认勇敢、残酷等情形表示疑虑。

## 把观察、显相或第二性质的词汇选作经验主义的基础

[第三章第 123–126、131 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=138>)

> secondary-quality empiricism

第三章先从说话者能做什么看候选词汇能否自立。鹦鹉和能使用颜色词的色盲者各能说明观察报告的一项条件。布兰顿继而试把对显相语言的批评移到第二性质上，亲自指出还须补证的步骤。

### 3826

例证　[`greenForColorBlindSpeakers`](../../PhilosophyLean/Brandom.lean#L1214)

若观察报告绿色要求既能看出绿又会用这个词推论，能辨绿却不会推论的鹦鹉和会作推论却不能这样辨绿的色盲说话者，都还不能作这种观察报告。两项本领各自都不足以成事。

~~~text
∀(A : 𝒰) (discriminates, reasonsWithGreen, observesGreen : A → Prop) (parrot, colorBlind : A) . (∀(a : A) . observesGreen(a) ⟶ discriminates(a) ∧ reasonsWithGreen(a)) ⟶ discriminates(parrot) ⟶ ¬reasonsWithGreen(parrot) ⟶ reasonsWithGreen(colorBlind) ⟶ ¬discriminates(colorBlind) ⟶ ¬observesGreen(parrot) ∧ ¬observesGreen(colorBlind) ∧ ¬(∀(a : A) . discriminates(a) ⟶ observesGreen(a)) ∧ ¬(∀(a : A) . reasonsWithGreen(a) ⟶ observesGreen(a))
~~~

**范围**　专取第 125 页给的两种情形，限于对绿的这种视觉辨别。后一位已经能在别的场合运用概念。

### 3827

概念与条件　[`dependenceOnPrimaryQualities`](../../PhilosophyLean/Brandom.lean#L1228)

若掌握一个概念也须掌握运用它所必需的概念，而且凡会用第二性质词的实践里都有一条必要的推论联系牵涉第一性质，就没有只凭第二性质词就能自立的非空实践。

~~~text
∀(V, C : 𝒰) (masters : V → C → Prop) (primary, secondary : C → Prop) (requires : C → C → Prop) . (∀(p : C) . primary(p) ⟶ ¬secondary(p)) ⟶ (∀(v : V) (p, q : C) . masters(v,p) ⟶ requires(p,q) ⟶ masters(v,q)) ⟶ (∀(v : V) . (∃(p : C) . masters(v,p) ∧ secondary(p)) ⟶ (∃(r, q : C) . masters(v,r) ∧ requires(r,q) ∧ primary(q))) ⟶ ¬(∃(v : V) . (∃(p : C) . masters(v,p)) ∧ (∀(p : C) . masters(v,p) ⟶ secondary(p)))
~~~

**范围**　按这里考察的分类，第一性质不属第二性质。最要紧的前提是确有不可少的跨类联系。第 126 页把这一步列为待证，第 131 页也只作推测。

## 苹果的背面和白色果肉

[第三章第 127–129 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=139>)

> an apple that has parts

布兰顿重读塞拉斯《现象主义》。若要用实际经验说明眼前这片弯曲的红表面属于一个苹果，还得说明把苹果转过来、切开，或离开厨房再折回去会看到什么。他先挑出虚拟语气，再转到塞拉斯着重追究的前件。

### 3950

辅助引理　[`turningAndCuttingNotPerformed`](../../PhilosophyLean/Brandom.lean#L1241)

若所记各次经验里既没有把苹果转过来，也没有切开它，限于这些经验的「转过来就会见红背面」和「转过来也见不到红背面」两个实质条件句都会成立。切开与白果肉的两句也是如此。

~~~text
∀(T : 𝒰) (turn, cut, redBack, whiteInside : T → Prop) . (∀(t : T) . ¬turn(t) ∧ ¬cut(t)) ⟶ (∀(t : T) . turn(t) ⟶ redBack(t)) ∧ (∀(t : T) . turn(t) ⟶ ¬redBack(t)) ∧ (∀(t : T) . cut(t) ⟶ whiteInside(t)) ∧ (∀(t : T) . cut(t) ⟶ ¬whiteInside(t))
~~~

**范围**　只对实际发生的事量化。相反的后件在这里同样容易满足，恰好说明这批实质条件句没有选出真的去做会有的经验。

### 3828

推论　[`appleBackAndCounterfactuals`](../../PhilosophyLean/Brandom.lean#L1250)

在尚未翻转、切开这只苹果的场合，若转过来会看见红背面，切开会见到白果肉，各自排除相反的预期，那么这两类虚拟条件句都不能照实际记录上的实质条件句来读。

~~~text
∀(T : 𝒰) (turn, cut, redBack, whiteInside : T → Prop) (would : (T → Prop) → (T → Prop) → Prop) . (∀(t : T) . ¬turn(t) ∧ ¬cut(t)) ⟶ would(turn,redBack) ⟶ would(cut,whiteInside) ⟶ (would(turn,redBack) ⟶ ¬would(turn,(λ(t : T) . ¬redBack(t)))) ⟶ (would(cut,whiteInside) ⟶ ¬would(cut,(λ(t : T) . ¬whiteInside(t)))) ⟶ ¬(∀(r : T → Prop) . would(turn,r) ↔ (∀(t : T) . turn(t) ⟶ r(t))) ∧ ¬(∀(r : T → Prop) . would(cut,r) ↔ (∀(t : T) . cut(t) ⟶ r(t)))
~~~

**范围**　承认这两种操作可以实行，并在这一假设下排除相反预期。布兰顿借此指出现象主义的解释方案本身已经需要可理解的模态用法。

## 接上伏欧表和看到表针偏转

[第三章第 128–131 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=142>)

> terminals of a volt-ohmeter

梦中也可以仿佛在转苹果，实际动作却没有发生。布兰顿把检查前件的办法转用于工具主义。表针偏转可以看见。说明怎样才算把伏欧表接上导线，又会用到仪表的功能、铜和绝缘等概念。

### 3829

例证　[`specifyingTheMeter`](../../PhilosophyLean/Brandom.lean#L1265)

取一条说明伏欧表测试的条件句，后件只说表针偏转等观察结果。若凡能说明这种测试的句子都须在前件用到理论词，那么这句的理论词就留在前件里，另换一种说法也没法将前后件里的理论词一并消去。

~~~text
∀(V, C : 𝒰) (theoretical : V → Prop) (usesBefore, usesAfter : C → V → Prop) (meterTest : C → Prop) . (∃(c : C) . meterTest(c) ∧ (∀(v : V) . usesAfter(c,v) ⟶ ¬theoretical(v))) ⟶ (∀(c : C) . meterTest(c) ⟶ (∃(v : V) . usesBefore(c,v) ∧ theoretical(v))) ⟶ (∃(c : C) . meterTest(c) ∧ (∀(v : V) . usesAfter(c,v) ⟶ ¬theoretical(v)) ∧ (∃(v : V) . usesBefore(c,v) ∧ theoretical(v))) ∧ ¬(∃(c : C) . meterTest(c) ∧ (∀(v : V) . usesBefore(c,v) ∨ usesAfter(c,v) ⟶ ¬theoretical(v)))
~~~

**范围**　第 130 页给出仪器构造和功能的理由。断定一切合用的前件都不能只用观察词，是需要这些理由支持的实质前提。

## 「纯铜必然导电」所认可的推论

[第三章第 134–136、140–142 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=148>)

> Pure copper necessarily conducts electricity

第 136 页提出两个困难。能作推论未必已经把它说成模态判断。说「纯铜必然导电」所认可的推论，也要同这句话说到的事分开。布兰顿据塞拉斯的晴空例解释语境所传达的东西。

### 3830

概念与条件　[`endorsingCopperInferences`](../../PhilosophyLean/Brandom.lean#L1282)

断言「纯铜必然导电」便承担这项规律的承诺，依所给规则也就认可了从纯铜到导电的推论。反过来，设说话者在实践中已认可这种推论却还不会用相应的模态词，他就已受这条规律约束，却没有把它说出来。

~~~text
∀(A, C : 𝒰) (practices : A → C → C → Prop) (committed, says, canFormulate : A → C → Prop) (pureCopper, conducts, law : C) . (∀(a : A) . practices(a,pureCopper,conducts) ↔ committed(a,law)) ⟶ (∀(a : A) (p : C) . says(a,p) ⟶ committed(a,p) ∧ canFormulate(a,p)) ⟶ (∃(a : A) . practices(a,pureCopper,conducts) ∧ ¬canFormulate(a,law)) ⟶ (∀(a : A) . says(a,law) ⟶ practices(a,pureCopper,conducts)) ∧ (∃(a : A) . practices(a,pureCopper,conducts) ∧ committed(a,law) ∧ ¬says(a,law))
~~~

**范围**　practices 记在反事实假设下也认可这项推论。第 136 页说还有别的认可方式，第 141 页把已承担的承诺同所能使用的字眼分开。

## 天晴和相信天晴

[第三章第 138–140 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=151>)

> The sky is clear

塞拉斯用天晴说明断言所传达的东西。布兰顿接着考察，哪些推论在把这句话移到条件句前件以后还站得住。天气照旧，原来有人作出断言这件事却没有跟进去。

### 3831

例证　[`clearSkyInAnAntecedent`](../../PhilosophyLean/Brandom.lean#L1296)

在例中通常的天气情形下，由晴可推不下雨。由布兰顿诚实断言天晴可推他相信天晴。取天晴而他并不相信的场合，当时仍可判不下雨，却没有他的诚实断言。「若晴，布兰顿就相信晴」因此不能普遍成立。

~~~text
∀(W : 𝒰) (clear, raining, assertsClear, believesClear : W → Prop) . (∀(w : W) . clear(w) ⟶ ¬raining(w)) ⟶ (∀(w : W) . assertsClear(w) ⟶ believesClear(w)) ⟶ (∃(w : W) . clear(w) ∧ ¬believesClear(w)) ⟶ (∃(w : W) . clear(w) ∧ ¬raining(w) ∧ ¬assertsClear(w)) ∧ ¬(∀(w : W) . clear(w) ⟶ believesClear(w))
~~~

**范围**　第 139 页先引塞拉斯谈断言时所传达的东西，再由布兰顿提出嵌入检验。把天气放在前件里，没有就此作出断言。

## 母狮追羚羊的推论在哪些附带条件下还成立

[第三章第 141–143 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=154>)

> The hungry lioness

添上「今天星期二」或「远处树上的甲虫又往上爬了些」，饥饿的母狮仍会去追羚羊。若改成心跳停止，便推不下去。布兰顿由这些例子说明，作描述就已要会辨别某些影响推论的条件，尽管判断会出错，也常常不全。

### 3832

例证　[`tuesdayAndTheDistantBeetle`](../../PhilosophyLean/Brandom.lean#L1307)

依第 142 页的判断，添上星期二或甲虫往上爬都不妨碍原推论，添上母狮心跳停止却会妨碍。因而原推论经得住某些添加，又经不住任意添加。

~~~text
∀(C : 𝒰) (follows : (C → Prop) → C → Prop) (base : C → Prop) (chase, tuesday, beetleMoves, heartStops : C) . follows(base,chase) ⟶ follows((λ(p : C) . base(p) ∨ p = tuesday),chase) ⟶ follows((λ(p : C) . base(p) ∨ p = beetleMoves),chase) ⟶ ¬follows((λ(p : C) . base(p) ∨ p = heartStops),chase) ⟶ (∃(p : C) . follows((λ(q : C) . base(q) ∨ q = p),chase)) ∧ (∃(p : C) . ¬follows((λ(q : C) . base(q) ∨ q = p),chase)) ∧ ¬(∀(s, t : C → Prop) (q : C) . follows(s,q) ⟶ (∀(p : C) . s(p) ⟶ t(p)) ⟶ follows(t,q)) ∧ (∀(p : C) . p = tuesday ∨ p = beetleMoves ⟶ follows((λ(q : C) . base(q) ∨ q = p),chase))
~~~

**范围**　base 收进母狮饥饿等原有前提。这里把两项无妨的增补逐项考察，依第 142 页分别判断，未把两项一起添入。

### 3833

推论　[`somePracticalAssessment`](../../PhilosophyLean/Brandom.lean#L1353)

若掌握描述概念就要认可某项用到它的推论，而认可推论本来就包括能就某些附加前提判断该保留还是撤回推论，那么连一次这种判断也不会作，就谈不上掌握这个概念。

~~~text
∀(A, C, I, H : 𝒰) (grasps : A → C → Prop) (uses : I → C → Prop) (takesAsGood : A → I → Prop) (retains, retracts : A → I → H → Prop) . (∀(a : A) (c : C) . grasps(a,c) ⟶ (∃(i : I) . uses(i,c) ∧ takesAsGood(a,i))) ⟶ (∀(a : A) (i : I) . takesAsGood(a,i) ⟶ (∃(h : H) . retains(a,i,h) ∨ retracts(a,i,h))) ⟶ (∀(a : A) (c : C) . (∀(i : I) (h : H) . uses(i,c) ⟶ ¬retains(a,i,h) ∧ ¬retracts(a,i,h)) ⟶ ¬grasps(a,c))
~~~

**范围**　retains、retracts 分别记运用者的判断。第 141 页容许判断不全或有误，第 142 页没有指定非得会判哪一项。

## 规律陈述与实质推论的承诺和根据

[第三章第 141–142 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=154>)

> committed or entitled

布兰顿按自己的读法复述塞拉斯。对一类能经得起反事实考察的推论有承诺或有根据，就相应地对规律陈述有承诺或有根据，反过来也一样。至于在什么条件下仍可以照推，还能回到同页的栗树例来说明。

### 3834

推论　[`statusOfALawAndOfAnInference`](../../PhilosophyLean/Brandom.lean#L1327)

若承担一项经得住反事实变化的推论，同承担明说它的规律陈述相应，对二者有无根据也分别相应，那么出现已承担却缺少根据的推论，恰与出现这种规律承诺相应。

~~~text
∀(I, L : 𝒰) (law : I → L) (committed, entitled : I → Prop) (committedToLaw, entitledToLaw : L → Prop) . (∀(i : I) . committed(i) ↔ committedToLaw(law(i))) ⟶ (∀(i : I) . entitled(i) ↔ entitledToLaw(law(i))) ⟶ ((∃(i : I) . committed(i) ∧ ¬entitled(i)) ↔ (∃(i : I) . committedToLaw(law(i)) ∧ ¬entitledToLaw(law(i))))
~~~

**范围**　第 142 页分别说到承诺和资格的来回对应。结论保留这两种地位的差别，是否真有这种个案还须另查。

### 3836

例证　[`chestnutsAndImmatureTrees`](../../PhilosophyLean/Brandom.lean#L91)

原例把栗树还幼小和遭了病害都列为不能照常推断结栗子的情形。凡要把某些附带条件一并列为仍可照推的范围，就得把这两种妨碍都留在范围之外。

~~~text
∀(H : 𝒰) (immature, blighted, bearsStillFollows : H → Prop) . (∀(h : H) . immature(h) ⟶ ¬bearsStillFollows(h)) ⟶ (∀(h : H) . blighted(h) ⟶ ¬bearsStillFollows(h)) ⟶ (∀(h : H) . bearsStillFollows(h) ⟶ ¬immature(h) ∧ ¬blighted(h)) ∧ (∀(keep : H → Prop) . (∀(h : H) . keep(h) ⟶ bearsStillFollows(h)) ⟶ ¬(∃(h : H) . keep(h) ∧ (immature(h) ∨ blighted(h))))
~~~

**范围**　bearsStillFollows 说这一步推论仍成立。这两项是第 142 页列举的例外。其余一切条件是否都不妨碍这一步，还得另作考察。

## 经验探究查明哪些规律，描述活动本身需要哪些联系

[第三章第 133–136、141–144 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=155>)

> framework of empirical description

布兰顿把康德和塞拉斯的模态命题落在实践能力上。哪些规律真成立要靠经验，能够作经验描述本身已要求懂得某些支持反事实推论的联系。由此他回到休谟式的模态疑虑。

### 3835

推论　[`noDescriptionWithoutLawlikeInferences`](../../PhilosophyLean/Brandom.lean#L1341)

若运用描述概念已会作某些规律性的推论，这些本领又正是用模态词明说相应联系所需的，那么不存在会作描述却全无这种实践根据的说话者。

~~~text
∀(A, C, I : 𝒰) (describes : A → C → Prop) (usesLaw : A → C → I → Prop) (canExplicate : A → I → Prop) . (∀(a : A) (c : C) . describes(a,c) ⟶ (∃(i : I) . usesLaw(a,c,i))) ⟶ (∀(a : A) (c : C) (i : I) . usesLaw(a,c,i) ⟶ canExplicate(a,i)) ⟶ ¬(∃(a : A) . (∃(c : C) . describes(a,c)) ∧ (∀(i : I) . ¬canExplicate(a,i)))
~~~

**范围**　canExplicate 指已具备所需本领，尚可缺少相应的词。量词位置容许随描述活动取出不同的推论。

## 用外延的元语言说明模态词

[第四章第 145–149 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=159>)

> accessibility relations

第 147 页承认克里普克的办法回答了有关逻辑表达力的疑虑。写出真值条件时仍得谈可能世界和可及关系。布兰顿认为，经验主义者关于我们怎样认识、怎样想到这些东西的疑虑还会留在这里。

### 3837

概念与条件　[`necessityOverAccessibleWorlds`](../../PhilosophyLean/Brandom.lean#L1371)

若必然性按在所有可及世界为真来读，而且世界的任一集合都可充当命题，那么从此处可及的世界恰好是满足此处全部必然命题的世界。

~~~text
∀(W : 𝒰) (accessible : W → W → Prop) (necessary : W → (W → Prop) → Prop) . (∀(u : W) (p : W → Prop) . necessary(u,p) ↔ (∀(v : W) . accessible(u,v) ⟶ p(v))) ⟶ (∀(u, v : W) . accessible(u,v) ↔ (∀(p : W → Prop) . necessary(u,p) ⟶ p(v)))
~~~

**范围**　倒过来推要把「从此处可及」本身选作一个关于世界的谓词。第 147 至 148 页指出外延元语言的说明里仍用到了可及关系，并追问我们怎样认识、怎样说到它。

## 概念的内容与它在经验判断中的运用

[第四章第 149–153 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=162>)

> implicit in their empirical use

第 150 页注 4 说明布兰顿为何把康德和塞拉斯的口号略作区别。按他的读法，塞拉斯把规律计入概念的内容，康德着眼于运用概念作经验判断时已经承担的联系。这一点可借「猫在垫上」见出。

### 3838

概念与条件　[`lawInContentAndInUse`](../../PhilosophyLean/Brandom.lean#L1604)

若用某概念作判断就承担参与规定该概念内容的联系，那么只要有规律参与规定这个概念，就能取出一条在有关判断中共同承担的规律。

~~~text
∀(C, L, J : 𝒰) (uses : J → C → Prop) (constitutive : C → L → Prop) (incurs : J → L → Prop) . (∀(j : J) (c : C) (l : L) . uses(j,c) ⟶ constitutive(c,l) ⟶ incurs(j,l)) ⟶ (∀(c : C) . (∃(l : L) . constitutive(c,l)) ⟶ (∃(l : L) . ∀(j : J) . uses(j,c) ⟶ incurs(j,l)))
~~~

**范围**　把从内容到运用这一步写成前提。按第 150 页注 4，康德着眼于运用本身，未必接受塞拉斯把规律算进特定概念的内容中这一步。

### 3839

例证　[`catOnTheMat`](../../PhilosophyLean/Brandom.lean#L1614)

若照明略有变化，猫仍可能在垫上。这样的情形还有生命。若小行星撞击已使地球上所有生命灭绝，那里便不可能仍有活猫在垫上。

~~~text
∀(W : 𝒰) (lightChange, lifeExtinct, livingCatOnMat, lifePresent : W → Prop) . (∃(w : W) . lightChange(w) ∧ livingCatOnMat(w)) ⟶ (∀(w : W) . livingCatOnMat(w) ⟶ lifePresent(w)) ⟶ (∀(w : W) . lifeExtinct(w) ⟶ ¬lifePresent(w)) ⟶ (∃(w : W) . lightChange(w) ∧ lifePresent(w)) ∧ ¬(∃(w : W) . lifeExtinct(w) ∧ livingCatOnMat(w))
~~~

**范围**　「猫在垫上」按地球上有只活猫来读。例子说的是在某项假设下是否还可能，并未要求每次改变照明都不惊动猫。

## 从暂不认可到能作判断，从观察报告到能推论

[第二章第 104 页，参看第四章第 155–158 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=168>)

> PP-necessary for the practices

图 4.2、4.3 的实线标明实践之间的需要和实践足以支持的用法。第 156 页先说明，为何能暂不认可就须能承担相应判断。另一图调用的是报告内容已经参与推论的论证。两图都从所需的实践指向依赖它的实践。

### 3840

推论　[`presuppositionOfLooksTalk`](../../PhilosophyLean/Brandom.lean#L1385)

按图 4.2 和前页的说明，掌握「看起来」要能暂不承担原判断，能这样保留又要能承担原判断。若后一能力足以用「是」，便没有会前一用法却不会后一用法的个案。

~~~text
∀(A, C : 𝒰) (usesLooks, usesIs, withholds, undertakes : A → C → Prop) . (∀(a : A) (p : C) . usesLooks(a,p) ⟶ withholds(a,p)) ⟶ (∀(a : A) (p : C) . withholds(a,p) ⟶ undertakes(a,p)) ⟶ (∀(a : A) (p : C) . undertakes(a,p) ⟶ usesIs(a,p)) ⟶ (∀(a : A) (p : C) . usesLooks(a,p) ⟶ usesIs(a,p)) ∧ ¬(∃(a : A) (p : C) . usesLooks(a,p) ∧ ¬usesIs(a,p))
~~~

**范围**　诸谓词都说会做什么。第一步来自对「看起来」用法的分析，单靠某套实践足以教会这种说法的箭头，推不出每个使用者都具有这项本领。

### 3841

推论　[`presuppositionOfReportTalk`](../../PhilosophyLean/Brandom.lean#L1397)

若能报告某事就能把它作为推出另一判断的理由，而会走这一步就会在推论中使用两项内容，那么凡能报告的内容都可用于推论，还可指出一项能由它支持的判断。

~~~text
∀(A, C : 𝒰) (observes, canReasonWith : A → C → Prop) (usesAsReason : A → C → C → Prop) . (∀(a : A) (p : C) . observes(a,p) ⟶ (∃(q : C) . usesAsReason(a,p,q))) ⟶ (∀(a : A) (p, q : C) . usesAsReason(a,p,q) ⟶ canReasonWith(a,p) ∧ canReasonWith(a,q)) ⟶ (∀(a : A) (p : C) . observes(a,p) ⟶ canReasonWith(a,p) ∧ (∃(q : C) . usesAsReason(a,p,q) ∧ canReasonWith(a,q)))
~~~

**范围**　图 4.3 所需的理由在第 104 页已经说明。观察所得的判断即使没从别的判断推来，也能往下推。

## 从莱尔的条件句到口袋里的铜币

[第四章第 161–163、166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=173>)

> inference tickets or licenses

第 161 页引莱尔说，从梯下走过未必倒霉，便是反驳那条迷信的办法。布兰顿把条件句同排除可能反例相联，再用口袋里的硬币说明，偶然概括也能支持有一定范围的反事实推论。

### 3842

例证　[`underALadder`](../../PhilosophyLean/Brandom.lean#L1409)

在同一批可能情形中，「从梯下走过就会倒霉」等于「不可能从梯下走过而当天没有倒霉」。莱尔反驳这句迷信，只须承认可能从梯下走过而当天无事。

~~~text
∀(W : 𝒰) (possible, underLadder, grief : W → Prop) . (∀(w : W) . grief(w) ∨ ¬grief(w)) ⟶ ((∀(w : W) . possible(w) ⟶ underLadder(w) ⟶ grief(w)) ↔ ¬(∃(w : W) . possible(w) ∧ underLadder(w) ∧ ¬grief(w))) ∧ ((∃(w : W) . possible(w) ∧ underLadder(w) ∧ ¬grief(w)) ⟶ ¬(∀(w : W) . possible(w) ⟶ underLadder(w) ⟶ grief(w)))
~~~

**范围**　取莱尔说的当日为限，逐个情形承认倒霉与否有定。这里把第 161 页的例子接到第 166 页对虚拟条件句的建议读法上。

### 3843

例证　[`drawingFromThePocket`](../../PhilosophyLean/Brandom.lean#L1425)

口袋里现有的硬币全是铜的。若所考虑的每次抽取都从这些硬币中取，随手取到哪枚都会是铜币。若确可抽取，还能取出一枚袋里的铜币作证。

~~~text
∀(C, D : 𝒰) (inPocket, copper : C → Prop) (allowed : D → Prop) (picked : D → C) . (∀(c : C) . inPocket(c) ⟶ copper(c)) ⟶ (∀(d : D) . allowed(d) ⟶ inPocket(picked(d))) ⟶ ((∃(d : D) . allowed(d)) ⟶ (∃(c : C) . inPocket(c) ∧ copper(c))) ∧ (∀(d : D) . allowed(d) ⟶ copper(picked(d)))
~~~

**范围**　抽取的范围是原先的口袋。布兰顿借此展示偶然概括也支持某些虚拟条件句。

### 3844

例证　[`addingTheSilverCoin`](../../PhilosophyLean/Brandom.lean#L106)

原袋中全是铜币。这枚银币若放进去，仍是银币，依例中两种材质的排斥就仍非铜币。它原先不在袋内，放进去后却成了「袋内全是铜币」的反例。

~~~text
∀(C : 𝒰) (before, after, copper, silver : C → Prop) (coin : C) . (∀(c : C) . before(c) ⟶ copper(c)) ⟶ (∀(c : C) . after(c) ↔ before(c) ∨ c = coin) ⟶ silver(coin) ⟶ (∀(c : C) . silver(c) ⟶ ¬copper(c)) ⟶ ¬before(coin) ∧ (∃(c : C) . after(c) ∧ ¬copper(c)) ∧ ¬(∀(c : C) . after(c) ⟶ copper(c))
~~~

**范围**　前后两批硬币只相差放进去的那一枚。布兰顿让放进袋里的动作保留材质。

## 划火柴时的强磁场、法拉第笼与氧气

[第四章第 163–165 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=176>)

> inside a Faraday cage

第 164 页把三个附带条件接在「划这根干燥、制作良好的火柴会点着」后面。第 165 页说，放弃有关法拉第笼的信念，就可能丢掉原来足以让磁场不再妨碍推论的理由。

### 3845

反例　[`unlessItDoesNotLight`](../../PhilosophyLean/Brandom.lean#L1625)

若在「一划就着」后面加一条保留，笼统排除划了却没点着的全部情形，那么在已经划了的场合，满足这条保留条件就等于点着了。合上这条保留再推出点着，便成了第 164 页说的平凡推论。

~~~text
∀(C : 𝒰) (strike, lights, proviso : C → Prop) . (∀(c : C) . lights(c) ∨ ¬lights(c)) ⟶ (∀(c : C) . proviso(c) ↔ ¬(strike(c) ∧ ¬lights(c))) ⟶ (∀(c : C) . strike(c) ⟶ (proviso(c) ↔ lights(c))) ∧ (∀(c : C) . proviso(c) ∧ strike(c) ⟶ lights(c))
~~~

**范围**　火柴是否点着依例有定。这里只考察布兰顿批评的那种总括读法。他主张通常所说的「其他条件相同」是在承认还会有未指明的妨碍。

### 3846

例证　[`matchInMagneticField`](../../PhilosophyLean/Brandom.lean#L1536)

原可从划推到点燃，添强磁场便不可，添笼子又可以，再添缺氧又不可。由此既能指出推论失效的一步，也能指出它恢复的一步，最后还能指出笼子并未抵消缺氧。

~~~text
∀(H : 𝒰) (licensed : List(H) → Prop) (field, cage, lowOxygen : H) . licensed([]) ⟶ ¬licensed([field]) ⟶ licensed([field,cage]) ⟶ ¬licensed([field,cage,lowOxygen]) ⟶ ¬(∀(hs : List(H)) (h : H) . licensed(hs) ⟶ licensed(hs ++ [h])) ∧ ¬(∀(hs : List(H)) (h : H) . ¬licensed(hs) ⟶ ¬licensed(hs ++ [h])) ∧ (∃(hs : List(H)) . licensed(hs) ∧ ¬licensed(hs ++ [lowOxygen]))
~~~

**范围**　序列记录背景信念依次增加。沿用第 164 页的假定来检查推论根据，不据此判断实际屏蔽磁场的物理效果。

## 从新信念查推论，再从推论查会妨碍它的新信念

[第四章第 165–166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=178>)

> a potential defeasor

第 165 页把信念变化同举证责任联系起来。添一条信念可能削弱已有理由，撤掉一条信念也可能让原已挡住的妨碍再起作用。第 166 页注 18 限制句长以保证非复合句的范围有限，在这个范围内可以倒过来查，再取补集。

### 3847

概念与条件　[`changesByInference`](../../PhilosophyLean/Brandom.lean#L1456)

给每种变化列出可能受影响的推论，逐条推论倒查，收进列它为待查项的那些变化。其余已列变化归入保留表。两表互不重叠，合起来恰好收全所列变化。

~~~text
∀(I, B : 𝒰) (eqI : DecidableEq(I)) (candidates : B → List(I)) (changes : List(B)) (i : I) (b : B) . (b ∈ review(candidates,changes,i) ↔ b ∈ changes ∧ i ∈ candidates(b)) ∧ (b ∈ retain(candidates,changes,i) ↔ b ∈ changes ∧ ¬(i ∈ candidates(b))) ∧ (b ∈ changes ↔ b ∈ review(candidates,changes,i) ∨ b ∈ retain(candidates,changes,i)) ∧ ¬(b ∈ review(candidates,changes,i) ∧ b ∈ retain(candidates,changes,i))
~~~

**范围**　凡未列出的变化，两表都没有。这里得到实践者据以复查的范围，是否真的受影响还要另查。

### 3848

辅助引理　[`recoveringTheReviewLists`](../../PhilosophyLean/Brandom.lean#L1640)

先按推论倒查、取补，得到保留表。对它再按变化倒查，找到的就是原来不用重查的项。再取一次补，原来须重查的项就逐一还原了。

~~~text
∀(I, B : 𝒰) (eqI : DecidableEq(I)) (eqB : DecidableEq(B)) (candidates : B → List(I)) (changes : List(B)) (inferences : List(I)) (b : B) (i : I) . b ∈ changes ⟶ i ∈ inferences ⟶ ((i ∈ retain(retain(candidates,changes),inferences,b) ↔ i ∈ candidates(b)) ∧ (i ∈ review(retain(candidates,changes),inferences,b) ↔ ¬(i ∈ candidates(b))))
~~~

**范围**　注 18 提出第一次倒查取补。这里用第二次倒查来核对，只对列出的变化和推论说成员资格，原先列了几次以及所列顺序不在内。

### 3849

推论　[`retentionAlongJustifiedInferences`](../../PhilosophyLean/Brandom.lean#L1501)

只看正在拿来作根据的推论和已列变化。若真正失效的推论一概会被列为待查，则保留表中每项都不使相应推论失效。反过来，若表中项项安全，便没有真正失效的推论被漏查。

~~~text
∀(I, B : 𝒰) (eqI : DecidableEq(I)) (candidates : B → List(I)) (changes : List(B)) (reliedOn : I → Prop) (defeats : B → I → Prop) . (∀(b : B) (i : I) . b ∈ changes ⟶ reliedOn(i) ⟶ defeats(b,i) ⟶ i ∈ candidates(b)) ↔ (∀(i : I) (b : B) . reliedOn(i) ⟶ b ∈ retain(candidates,changes,i) ⟶ ¬defeats(b,i))
~~~

**范围**　defeats 另记推论的确失效。第 166 页的倒查给的是实践中承认的范围，这个条件说明它何时可放心沿用。

### 3850

辅助引理　[`smallerRangeWithMoreReviews`](../../PhilosophyLean/Brandom.lean#L1521)

对这条推论，若需重查的变化一个不减又添了一项，则后来能照旧沿用的范围完全包含在原范围中，而且有原可沿用、后来要查的变化。

~~~text
∀(I, B : 𝒰) (eqI : DecidableEq(I)) (first, more : B → List(I)) (changes : List(B)) (i : I) . (∀(b : B) . b ∈ changes ⟶ i ∈ first(b) ⟶ i ∈ more(b)) ⟶ (∃(b : B) . b ∈ changes ∧ i ∈ more(b) ∧ ¬(i ∈ first(b))) ⟶ (∀(b : B) . b ∈ retain(more,changes,i) ⟶ b ∈ retain(first,changes,i)) ∧ (∃(b : B) . b ∈ retain(first,changes,i) ∧ ¬(b ∈ retain(more,changes,i)))
~~~

**范围**　从注 18 的取补方法推出这一结果，比较的是两次复查安排。列为待查并没有断言推论已经错了。

## 撤掉原先足以抵御干扰的一项信念

[第四章第 160–166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=177>)

> a Faraday cage inside the field

第 165 页说，收回一项信念可能连带失去一项用来挡住干扰的理由。例如不再相信火柴在法拉第笼内，就得重看强磁场会不会使原推论失效。第 166 页再把应当复查的范围同可以保留的范围联系起来。

### 3851

例证　[`droppingTheCagePremise`](../../PhilosophyLean/Brandom.lean#L1660)

同时相信有磁场和笼子时，依原例仍能从划火柴推到点燃。只相信有磁场时不能如此推。于是能指出只撤掉笼子这一项、仍保有磁场这一项，却使推论失去原有根据的变动。

~~~text
∀(H : 𝒰) (canRely : (H → Prop) → Prop) (field, cage : H) . field ≠ cage ⟶ canRely((λ(h : H) . h = field ∨ h = cage)) ⟶ ¬canRely((λ(h : H) . h = field)) ⟶ (∃(s, t : H → Prop) . canRely(s) ∧ ¬canRely(t) ∧ (∀(h : H) . t(h) ↔ s(h) ∧ h ≠ cage) ∧ t(field))
~~~

**范围**　撤掉的是抵御妨碍的前提。停止凭这一理由下判断，还没有断定火柴一定没点着。

### 3852

推论　[`expressingTheRetainedRange`](../../PhilosophyLean/Brandom.lean#L1548)

指定一批列过的假设。把这条推论看成经得住其中每一项，按表来说，恰好就是这批假设里没有一项是要为它复查的。

~~~text
∀(I, B : 𝒰) (eqI : DecidableEq(I)) (candidates : B → List(I)) (changes : List(B)) (i : I) (scope : B → Prop) . (∀(b : B) . scope(b) ⟶ b ∈ changes) ⟶ ((∀(b : B) . scope(b) ⟶ b ∈ retain(candidates,changes,i)) ↔ ¬(∃(b : B) . scope(b) ∧ b ∈ review(candidates,changes,i)))
~~~

**范围**　这里仿第 166 页从反面表述范围，只把原有实践区分明说出来。用它作客观的模态判断，还须说明这些区分为何正确。

## 科达是狗所排除的情形

[第四章第 166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=178>)

> Coda is a mammal

第 166 页从不相容关系说后承。凡与科达是哺乳动物不相容的，也与科达是狗不相容。所以即使只从后件说起，也学到了一项有关前件的事。

### 3853

推论　[`codaIsADog`](../../PhilosophyLean/Brandom.lean#L1562)

若同科达是哺乳动物不相容的都同它是狗不相容，那么凡能同它是狗相容的，也同它是哺乳动物相容。按同一办法从哺乳动物再推出别的判断，这个判断也从是狗推出。

~~~text
∀(C : 𝒰) (excludes : C → C → Prop) (dog, mammal : C) . (∀(q : C) . excludes(mammal,q) ⟶ excludes(dog,q)) ⟶ (∀(q : C) . ¬excludes(dog,q) ⟶ ¬excludes(mammal,q)) ∧ (∀(r : C) . (∀(q : C) . excludes(r,q) ⟶ excludes(mammal,q)) ⟶ (∀(q : C) . excludes(r,q) ⟶ excludes(dog,q)))
~~~

**范围**　把实质不相容直接当作关系来用。后承中的排斥从后件传回前件。

## 用不相容关系再看口袋里的硬币

[第四章第 162、166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=174>)

> which in fact is silver

第 162 页设想把手里一枚银币放进口袋。银币与铜币相斥，银币却可以在袋中。把这个例子用到第 166 页的不相容关系上，就能看出为什么「在袋中」推不出「是铜币」。在《在说与做之间》第五讲第 125 页，布兰顿明说了这层关系。

### 3854

例证　[`silverCompatibleWithPocket`](../../PhilosophyLean/Brandom.lean#L1674)

就实际情形说，这枚钱若在袋中就是铜的。银和铜不相容，银同在袋中却相容。因此实际的条件句可以成立，按不相容关系给出的后承却不成立。

~~~text
∀(C : 𝒰) (excludes : C → C → Prop) (actual : C → Prop) (inPocket, copper, silver : C) . (actual(inPocket) ⟶ actual(copper)) ⟶ excludes(copper,silver) ⟶ ¬excludes(inPocket,silver) ⟶ (actual(inPocket) ⟶ actual(copper)) ∧ ¬(∀(q : C) . excludes(copper,q) ⟶ excludes(inPocket,q))
~~~

**范围**　把第 162 页的银币放进第 166 页的判准里。《在说与做之间》第五讲第 125 页说明，检验排斥所用的判断不必本身在眼下为真。

## 从断言色样红到承担它有颜色、不绿

[第四章第 169–172 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=181>)

> The swatch is red

布兰顿从玩记分游戏的例子谈断言。说了色样红，按规则还应准备说它有颜色，也要承担它不绿。说话人未必总按应有的方式行动。第 171 页进而考察被要求为原判断给出理由时所要表明的根据。

### 3855

例证　[`redSwatchAndColoredSwatch`](../../PhilosophyLean/Brandom.lean#L1571)

断言色样红就承担了这个判断，依其推论后果还承担色样有颜色和不绿。若没有准备好说它有颜色，就能指出一项已承担却还没准备说出的内容。

~~~text
∀(C : 𝒰) (asserts, committed, prepared : C → Prop) (red, colored, notGreen : C) . (∀(p : C) . asserts(p) ⟶ committed(p)) ⟶ (committed(red) ⟶ committed(colored) ∧ committed(notGreen)) ⟶ asserts(red) ⟶ committed(colored) ∧ committed(notGreen) ∧ (¬prepared(colored) ⟶ (∃(p : C) . committed(p) ∧ ¬prepared(p)))
~~~

**范围**　第 169 页说明说话者可能没有相应的反应倾向。第 170 页补出同绿色相斥这一后果。

### 3946

推论　[`consequencesOfAnAssertion`](../../PhilosophyLean/Brandom.lean#L118)

若断言使说话者承担原判断，每一步有关的后承又把承诺传到下一项，那么直接后果以及从它再得的后果也都已承担。

~~~text
∀(C : 𝒰) (asserts, committed : C → Prop) (consequence : C → C → Prop) (p : C) . asserts(p) ⟶ (∀(x : C) . asserts(x) ⟶ committed(x)) ⟶ (∀(x, y : C) . consequence(x,y) ⟶ committed(x) ⟶ committed(y)) ⟶ (∀(q : C) . consequence(p,q) ⟶ committed(q) ∧ (∀(r : C) . consequence(q,r) ⟶ committed(r)))
~~~

**范围**　在同一次评定中沿用同一组承诺规则。说话人未必已经把每项后果逐句说出来。

### 3856

概念与条件　[`demandForAReason`](../../PhilosophyLean/Brandom.lean#L129)

断言使说话者承担判断，也承认至少在某些场合可以被索取理由。若以推论答得了这次追问，就能举出他有根据接受、又能支持原判断的前提。若能支持原判断的前提他一概无据接受，就还不能这样作答。

~~~text
∀(A, C, S : 𝒰) (asserts, committed, entitled : A → C → Prop) (mayAsk : S → A → C → Prop) (answers : S → A → C → C → Prop) (warrants : C → C → Prop) . (∀(a : A) (p : C) . asserts(a,p) ⟶ committed(a,p) ∧ (∃(s : S) . mayAsk(s,a,p))) ⟶ (∀(s : S) (a : A) (p, q : C) . answers(s,a,p,q) ⟶ entitled(a,q) ∧ warrants(q,p)) ⟶ (∀(a : A) (p : C) . asserts(a,p) ⟶ (∃(s : S) . mayAsk(s,a,p) ∧ committed(a,p) ∧ ((∃(q : C) . answers(s,a,p,q)) ⟶ (∃(q : C) . entitled(a,q) ∧ warrants(q,p))) ∧ ((∀(q : C) . warrants(q,p) ⟶ ¬entitled(a,q)) ⟶ ¬(∃(q : C) . answers(s,a,p,q)))))
~~~

**范围**　answers 只记成功给出推论根据的答复。一个前提可以合记一组理由。是否能给出这样的答复，得在承担判断以后再看他能援用哪些前提。

### 3857

推论　[`warrantUpstreamCommitmentDownstream`](../../PhilosophyLean/Brandom.lean#L1684)

若说话者对一项前提有根据，且据此可为原判断辩护，就有根据作原判断。由已承担这项判断，又须承担从它传下的每一项承诺。

~~~text
∀(C : 𝒰) (committed, entitled : C → Prop) (transmitsWarrant, transmitsCommitment : C → C → Prop) (claim : C) . committed(claim) ⟶ (∀(p, q : C) . transmitsWarrant(p,q) ⟶ entitled(p) ⟶ entitled(q)) ⟶ (∀(p, q : C) . transmitsCommitment(p,q) ⟶ committed(p) ⟶ committed(q)) ⟶ (∃(r : C) . transmitsWarrant(r,claim) ∧ entitled(r)) ⟶ entitled(claim) ∧ (∀(s : C) . transmitsCommitment(claim,s) ⟶ committed(s))
~~~

**范围**　第 171 至 172 页说到从上游继承资格和向下游承担后果。两步各用自己的推论关系。

## 用规范句明说原来在实践中对说话人的态度

[第四章第 168–173 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=184>)

> response substitution

在交谈中会把某判断记作对方的承诺，也会区别他是否有理由作这项判断。第 172 页说明怎样引入「某人承担这一判断」和「某人有资格作这一判断」。原有的实际态度给出可以怎样说，作出这种断言又有相应的实践要求。

### 3858

概念与条件　[`sayingWhatOneAttributes`](../../PhilosophyLean/Brandom.lean#L1583)

每遇到实际把一项判断算作某人的承诺，就配上「他承担这项判断」。把他当作有资格作这判断的，也配上相应的资格句。这样得到的每一句都能追溯到一项实际态度，凡接受这两条引入规则的，都须准许这些句子。

~~~text
∀(A, C, S : 𝒰) (asCommitted, asEntitled : A → C → Prop) (commitmentSentence, entitlementSentence : A → C → S) . (∃(licensed : S → Prop) . (∀(a : A) (p : C) . asCommitted(a,p) ⟶ licensed(commitmentSentence(a,p))) ∧ (∀(a : A) (p : C) . asEntitled(a,p) ⟶ licensed(entitlementSentence(a,p))) ∧ (∀(s : S) . licensed(s) ⟶ (∃(a : A) (p : C) . (asCommitted(a,p) ∧ s = commitmentSentence(a,p)) ∨ (asEntitled(a,p) ∧ s = entitlementSentence(a,p)))) ∧ (∀(other : S → Prop) . (∀(a : A) (p : C) . asCommitted(a,p) ⟶ other(commitmentSentence(a,p))) ⟶ (∀(a : A) (p : C) . asEntitled(a,p) ⟶ other(entitlementSentence(a,p))) ⟶ (∀(s : S) . licensed(s) ⟶ other(s))))
~~~

**范围**　构造的只是由两条规则直接准许断言的句子。布兰顿在第 172 页说这里用到了反应替换。得到断言许可，尚未说已作出了断言。

### 3859

推论　[`practicalConsequencesOfAttribution`](../../PhilosophyLean/Brandom.lean#L1697)

乙断言甲承担了「色样红」这个判断，便须在实践中把这项承诺算在甲名下。依照书中的记分办法，乙还须把有颜色和不绿也算进去。若乙又断言甲有资格判它红，就还须在实践中这样看待甲。

~~~text
∀(A, C, S : 𝒰) (commitmentSentence, entitlementSentence : A → C → S) (asserted : A → S → Prop) (mustAttributeCommitment, mustAttributeEntitlement : A → A → C → Prop) (red, colored, notGreen : C) . (∀(b, a : A) (p : C) . asserted(b,commitmentSentence(a,p)) ⟶ mustAttributeCommitment(b,a,p)) ⟶ (∀(b, a : A) (p : C) . asserted(b,entitlementSentence(a,p)) ⟶ mustAttributeEntitlement(b,a,p)) ⟶ (∀(b, a : A) . mustAttributeCommitment(b,a,red) ⟶ mustAttributeCommitment(b,a,colored) ∧ mustAttributeCommitment(b,a,notGreen)) ⟶ (∀(b, a : A) . asserted(b,commitmentSentence(a,red)) ⟶ mustAttributeCommitment(b,a,red) ∧ mustAttributeCommitment(b,a,colored) ∧ mustAttributeCommitment(b,a,notGreen) ∧ (asserted(b,entitlementSentence(a,red)) ⟶ mustAttributeEntitlement(b,a,red)))
~~~

**范围**　第 172 页的 must 约束乙。由说红到承担有颜色和不绿，依第 169 至 170 页。作出资格归属是另一个条件。乙后来是否照办还须另看。

## 弗雷格以推论后果比较两个判断的内容

[第五章第 175–178 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=189>)

> The Greeks defeated the Persians at Plataea

布兰顿引《概念文字》第三节的普拉提亚战例。希腊人打败波斯人，换作波斯人被希腊人打败，配上同样的其他判断，仍能作出同样的推论。布兰顿还从弗雷格的一般性记号读出规律的力量。

### 3860

概念与条件　[`plataeaInActiveAndPassive`](../../PhilosophyLean/Brandom.lean#L1719)

在普拉提亚一役的主动、被动两句话后面添上同样的辅助判断。若每次都得到相同的后果，那么把辅助判断限定在某个范围内，始终能推出的结论也相同。反过来，将范围收窄到只剩原来的一组，就又得到原来的逐组判准。

~~~text
∀(C, A : 𝒰) (derives : C → A → C → Prop) (greeksDefeatedPersians, persiansDefeatedByGreeks : C) . (∀(a : A) (q : C) . derives(greeksDefeatedPersians,a,q) ↔ derives(persiansDefeatedByGreeks,a,q)) ↔ (∀(scope : A → Prop) (q : C) . (∀(a : A) . scope(a) ⟶ derives(greeksDefeatedPersians,a,q)) ↔ (∀(a : A) . scope(a) ⟶ derives(persiansDefeatedByGreeks,a,q)))
~~~

**范围**　第 177 页引弗雷格的战例。这里按给定同一组辅助判断后双向换句来读，并借布兰顿对一般性的解释再考察一个范围内都适用的推论。

## 长尾猴的三种警报和相应的行动

[第五章第 179–182 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=193>)

> three vervet cries

蛇、鹰和豹分别引起不同的叫声。幼猴还学会听到哪一种该跳起、隐蔽或爬高。布兰顿由此说明，理解这些叫声为什么有了从下方或上方来袭的意味，还须看叫声之后适宜怎样行动。

### 3861

例证　[`responsesToVervetAlarms`](../../PhilosophyLean/Brandom.lean#L1737)

按原例，蛇、鹰和豹引起的警报分别要求跳起、躲避、爬高。若对一种叫声有相应的一种合宜行动，这三种行动又各不相同，便可从行动反推三种警报的叫法有别。

~~~text
∀(T, C, A : 𝒰) (elicits : T → C → Prop) (response : C → A) (snake, eagle, leopard : T) (jump, cover, climb : A) . (∃(c : C) . elicits(snake,c)) ⟶ (∃(c : C) . elicits(eagle,c)) ⟶ (∃(c : C) . elicits(leopard,c)) ⟶ (∀(c : C) . elicits(snake,c) ⟶ response(c) = jump) ⟶ (∀(c : C) . elicits(eagle,c) ⟶ response(c) = cover) ⟶ (∀(c : C) . elicits(leopard,c) ⟶ response(c) = climb) ⟶ jump ≠ cover ⟶ jump ≠ climb ⟶ cover ≠ climb ⟶ (∃(s, e, l : C) . elicits(snake,s) ∧ elicits(eagle,e) ∧ elicits(leopard,l) ∧ response(s) = jump ∧ response(e) = cover ∧ response(l) = climb ∧ s ≠ e ∧ s ≠ l ∧ e ≠ l)
~~~

**范围**　把训练中一种叫声所要求的合宜反应写成函数。布兰顿明确把例子放在非推论的层次。辨别警报还要从响起叫声后应该怎么做来看。

## 物理规律、概念联系和先天可知性的冲突

[第五章第 184–186 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=197>)

> an inconsistent triad

塞拉斯把物理规律表达的联系算作概念联系，又承认自然规律要由经验确立。第 185 页把「概念上的必然和可能能先天地确立」并列为第三条。按布兰顿的解释，塞拉斯舍去的正是第三条。

### 3862

推论　[`physicalModalitiesAndAPrioriKnowledge`](../../PhilosophyLean/Brandom.lean#L1759)

取一项物理上的必然或可能。若它属于概念模态，又必须经过经验才能确立，就有了概念上的必然或可能却不能先天地确立的事例，第三条的全称说法遂不能成立。

~~~text
∀(C : 𝒰) (physicalNecessity, physicalPossibility, conceptual, needsExperience, aPriori : C → Prop) . (∃(p : C) . physicalNecessity(p) ∨ physicalPossibility(p)) ⟶ (∀(p : C) . physicalNecessity(p) ∨ physicalPossibility(p) ⟶ conceptual(p)) ⟶ (∀(p : C) . physicalNecessity(p) ∨ physicalPossibility(p) ⟶ needsExperience(p)) ⟶ (∀(p : C) . needsExperience(p) ⟶ ¬aPriori(p)) ⟶ (∃(p : C) . conceptual(p) ∧ needsExperience(p) ∧ ¬aPriori(p)) ∧ ¬(∀(p : C) . conceptual(p) ⟶ aPriori(p))
~~~

**范围**　把「必须经验地确立」明读为不能只凭先天根据确立。还须真有一项这样的物理模态，原文接着说到自然规律的发现。

## 用条件句明说推论，再说明它经得住的附加假设

[第五章第 189–194 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=203>)

> conditional claim

布兰顿先用条件句说明，认可推论所需的本领怎样转成说一句话的本领。模态词还把经得住哪些附加假设说出来。第 193 页注 24 提醒，不要从前提实际成立和推论必然可作，直接走到后件本身必然成立。

### 3863

推论　[`conditionalForAnEndorsedInference`](../../PhilosophyLean/Brandom.lean#L1774)

若认可一项推论就承担相应的条件句，承担条件句又须认可所表达的推论，那么用同一个条件句去明说两项推论，就不能对一项认可而对另一项不认可。

~~~text
∀(C, S : 𝒰) (sentence : C → C → S) (endorses : C → C → Prop) (committed : S → Prop) . (∀(p, q : C) . endorses(p,q) ⟶ committed(sentence(p,q))) ⟶ (∀(p, q : C) . committed(sentence(p,q)) ⟶ endorses(p,q)) ⟶ (∀(p, q, r, s : C) . sentence(p,q) = sentence(r,s) ⟶ (endorses(p,q) ↔ endorses(r,s)))
~~~

**范围**　第 191 页的两条使用规则共同限制了怎样把实作区分写成句子。要说明模态词还须把推论经得住的变化说出来。

### 3864

概念与条件　[`suppressingTheAntecedent`](../../PhilosophyLean/Brandom.lean#L1786)

若由前件真和条件句必然成立总可推出后件必然真，令后件就是前件，所有实际成立的命题就都成了必然真。反过来，若实际真全都必然，前件在每个可及处也成立，那一步才可普遍作出。

~~~text
∀(W : 𝒰) (accessible : W → Prop) (actual : W) . (∀(p, q : W → Prop) . p(actual) ⟶ (∀(w : W) . accessible(w) ⟶ p(w) ⟶ q(w)) ⟶ (∀(w : W) . accessible(w) ⟶ q(w))) ↔ (∀(p : W → Prop) . p(actual) ⟶ (∀(w : W) . accessible(w) ⟶ p(w)))
~~~

**范围**　第 193 页注 24 指出这项模态谬误。这里把它当作一条对任意命题可用的规则，查出通用所需的条件。

### 3865

例证　[`releasingTheBook`](../../PhilosophyLean/Brandom.lean#L1798)

依布兰顿给的判断，星期二或天气略凉还可推书会落地，桌子移到下方或有人接住便不可。前两项界定出原推论照旧可用的一段范围，后两项不在其中，推论也不能任意扩张。

~~~text
∀(H : 𝒰) (stillFollows : H → Prop) (tuesday, cooler, tableMoved, caught : H) . stillFollows(tuesday) ⟶ stillFollows(cooler) ⟶ ¬stillFollows(tableMoved) ⟶ ¬stillFollows(caught) ⟶ (∃(range : H → Prop) . range(tuesday) ∧ range(cooler) ∧ (∀(h : H) . range(h) ⟶ stillFollows(h)) ∧ ¬range(tableMoved) ∧ ¬range(caught)) ∧ ¬(∀(h : H) . stillFollows(h))
~~~

**范围**　第 193 页承认这些判断可能有误。第 194 页以此说明个别解释要能经受某些反事实变化，未必都有一条无所限制的规律作根据。

## 物理规律、没有概念使用者的历史与真理

[第五章第 195–198 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=207>)

> “modal realism” I mean the conjunction

布兰顿将模态实在论分为 MR1 至 MR3。某些模态判断为真，它们陈述事实，其中有些事实即使从未有过概念使用者也会成立。第 196 页的物理学论证和次页注 30 的光子论证都涉及时间，所须说明的依赖关系却有不同的范围。

### 3867

概念与条件　[`unchangedBeforeConceptUsers`](../../PhilosophyLean/Brandom.lean#L1815)

若规律在同一段历史里不随时间改变，今天成立，就在还没有概念使用者的早期已经成立。对从来没有概念使用者的各段历史，要说每一时刻都成立，恰须先能在每段历史的指定时刻确立这条规律。

~~~text
∀(H, T : 𝒰) (law, users : H → T → Prop) (ours : H) (early, now : T) . law(ours,now) ⟶ ¬users(ours,early) ⟶ (∀(h : H) (s, t : T) . law(h,s) ⟶ law(h,t)) ⟶ law(ours,early) ∧ ¬users(ours,early) ∧ ((∀(h : H) . (∀(t : T) . ¬users(h,t)) ⟶ law(h,early)) ↔ (∀(h : H) . (∀(t : T) . ¬users(h,t)) ⟶ (∀(s : T) . law(h,s))))
~~~

**范围**　布兰顿认为物理学也支持在无人历史中保留规律。跨历史的判断在此单列，时间不变性只作各段内部的推演。这里没有证明诺特定理。

### 3868

概念与条件　[`factsIndependentOfConceptUsers`](../../PhilosophyLean/Brandom.lean#L1828)

一条眼下成立的物理规律给出一个为真的模态内容。按布兰顿取自弗雷格的说法，真的可思内容就是事实。若这条规律有时间对称性，而且在每段始终没有概念使用者的历史里也都已知有一时成立，便能同时说它在人类出现以前已经成立，在那些历史里也一直成立。

~~~text
∀(C, H, T : 𝒰) (modal, trueHere, fact : C → Prop) (users : H → T → Prop) (holds : C → H → T → Prop) (law : C) (ours : H) (early, now : T) . (∀(c : C) . fact(c) ↔ trueHere(c)) ⟶ (∀(c : C) . trueHere(c) ↔ holds(c,ours,now)) ⟶ modal(law) ⟶ holds(law,ours,now) ⟶ ¬users(ours,early) ⟶ (∀(h : H) (s, t : T) . holds(law,h,s) ⟶ holds(law,h,t)) ⟶ (∀(h : H) . (∀(t : T) . ¬users(h,t)) ⟶ holds(law,h,early)) ⟶ (∃(c : C) . modal(c) ∧ trueHere(c)) ∧ (∀(c : C) . modal(c) ⟶ trueHere(c) ⟶ fact(c)) ∧ (∃(c : C) . modal(c) ∧ fact(c) ∧ holds(c,ours,early) ∧ (∀(h : H) . (∀(t : T) . ¬users(h,t)) ⟶ (∀(t : T) . holds(c,h,t))))
~~~

**范围**　依第 195 页分列 MR1 至 MR3。时间对称这一步沿用前式。关于无人历史的前提另取第 196 页布兰顿对物理学承诺的判断。第 208 至 212 页还要说明陈述怎样才算描述了客观事实。

### 3869

推论　[`photonsAndTense`](../../PhilosophyLean/Brandom.lean#L1844)

依逐时的真谓词消去规则，今天说「那时有光子」为真，同「有光子」在那时为真相合。若那时已有光子却还没有断言活动，就有当时为真的内容而无当时作出的断言。

~~~text
∀(T, A : 𝒰) (photons : T → Prop) (claiming : T → A → Prop) (trueAt : T → Prop → Prop) (early, now : T) . (∀(t : T) (p : Prop) . trueAt(t,p) ↔ p) ⟶ photons(early) ⟶ (∀(a : A) . ¬claiming(early,a)) ⟶ (trueAt(now,photons(early)) ↔ trueAt(early,photons(early))) ∧ trueAt(early,photons(early)) ∧ ¬(∃(a : A) . claiming(early,a))
~~~

**范围**　第 196 页注 30 续至次页。用指定时间求值来处理「那时」，保留可断言的内容同作出断言的事件之别。

## 方和圆相斥，方和绿只是不同

[第五章第 199–202 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=212>)

> Square and circular

第 200 页说，方形与绿色可以同属一物，两者依然有别，因为圆形同方形不相容，却可以同绿色并存。注 33 再说明怎样从标记所连的排斥范围开始，辨认异名、差别和排斥。

### 3870

例证　[`squareAndGreenDiffer`](../../PhilosophyLean/Brandom.lean#L1857)

方形与圆形不相容，绿色与圆形相容。即使方形与绿色可以同属一物，拿圆形作证也足以判明两者有别。

~~~text
∀(P : 𝒰) (excludes : P → P → Prop) (square, circular, green : P) . excludes(square,circular) ⟶ ¬excludes(green,circular) ⟶ ¬excludes(square,green) ⟶ square ≠ green ∧ ¬excludes(square,green) ∧ (∃(p : P) . excludes(square,p) ∧ ¬excludes(green,p))
~~~

**范围**　布兰顿借第三项性质说明所谓单纯差别。排斥在这里说同一图形不能兼有，兼有绿色与方形本身并无妨碍。

### 3871

推论　[`differenceDoesNotPickTheExcludedPair`](../../PhilosophyLean/Brandom.lean#L1866)

方形异于圆形，也异于绿色。前一对相斥，后一对相容。单知两项相异，便既不能一概判作相斥，也不能一概判作相容。

~~~text
∀(P : 𝒰) (excludes : P → P → Prop) (square, circular, green : P) . (∀(p : P) . ¬excludes(p,p)) ⟶ excludes(square,circular) ⟶ ¬excludes(green,circular) ⟶ ¬excludes(square,green) ⟶ (square ≠ circular ∧ square ≠ green) ∧ ¬(∀(p, q : P) . p ≠ q ⟶ excludes(p,q)) ∧ ¬(∀(p, q : P) . p ≠ q ⟶ ¬excludes(p,q))
~~~

**范围**　依原例取不会同自身相斥的性质。这里考察「相异」这个判断本身能推出什么。

### 3872

概念与条件　[`equivalenceByExcludedLabels`](../../PhilosophyLean/Brandom.lean#L2021)

只要两个标记排斥的各个标记相同，就归在一类。这一关系满足自反、对称、传递，所以能据以分出等价类。

~~~text
∀(L : 𝒰) (excludes : L → L → Prop) . (∀(x : L) . sameExclusions(excludes,x,x)) ∧ (∀(x, y : L) . sameExclusions(excludes,x,y) ⟶ sameExclusions(excludes,y,x)) ∧ (∀(x, y, z : L) . sameExclusions(excludes,x,y) ⟶ sameExclusions(excludes,y,z) ⟶ sameExclusions(excludes,x,z))
~~~

**范围**　按注 33，先在标记层次归类，随后才把同类的标记看作同一性质的标记。

### 3873

推论　[`substitutionOfPropertyLabels`](../../PhilosophyLean/Brandom.lean#L2031)

若排斥相互成立，给定两对各自同类的标记，原来两个标记相斥，恰好等同于把两端都换成同类标记后仍相斥。

~~~text
∀(L : 𝒰) (excludes : L → L → Prop) (a, b, c, d : L) . (∀(x, y : L) . excludes(x,y) ⟶ excludes(y,x)) ⟶ sameExclusions(excludes,a,b) ⟶ sameExclusions(excludes,c,d) ⟶ (excludes(a,c) ↔ excludes(b,d))
~~~

**范围**　换第一端直接查排斥范围。换第二端须借助相互排斥，把它转到第一端来查。

### 3874

推论　[`exclusiveDifferenceSeparatesClasses`](../../PhilosophyLean/Brandom.lean#L2011)

若没有标记与自身相斥，甲又排斥乙，两者排斥的范围就有别。凡与乙同类的标记也都不会与甲同类。

~~~text
∀(L : 𝒰) (excludes : L → L → Prop) (a, b : L) . (∀(x : L) . ¬excludes(x,x)) ⟶ excludes(a,b) ⟶ ¬sameExclusions(excludes,a,b) ∧ (∀(c : L) . sameExclusions(excludes,c,b) ⟶ ¬sameExclusions(excludes,a,c))
~~~

**范围**　乙本身就是区别两份排斥范围的一项。这一步从排斥推出不同类，反向仍要看两者是否真的相斥。

## 性质有反项，布兰顿的左腿却没有

[第一章第 69 页，参看第五章第 201–202 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=213>)

> my left leg

第 201 页先取「质量大于五克」，再取自己的左腿。腿既不同于巴赫的第二首《勃兰登堡协奏曲》，也不同于弗雷格。对象的反项却得同时与两者相同。布兰顿用这种不对称说明为何个体所能有的性质不能任意组合。

### 3875

例证　[`leftLegConcertoAndFrege`](../../PhilosophyLean/Brandom.lean#L1888)

若有对象恰具布兰顿左腿没有的全部性质，它便有与巴赫那首协奏曲相同、与弗雷格相同这两项性质。由此会推出协奏曲与弗雷格相同，反项的要求遂不能成立。

~~~text
∀(O : 𝒰) (leg, concerto, frege : O) . leg ≠ concerto ⟶ leg ≠ frege ⟶ concerto ≠ frege ⟶ ¬(∃(other : O) . ∀(p : O → Prop) . p(other) ↔ ¬p(leg))
~~~

**范围**　把第一章第 69 页的同一性论证用于第 201 页的实物和人。反证从全体性质中只取了与指定对象相同的性质。

### 3876

概念与条件　[`overFiveGramsAndItsConverse`](../../PhilosophyLean/Brandom.lean#L1878)

在可谈质量的对象上，取「质量不大于五克」就得到原性质的反项。任何两个恰用于大于五克这一性质所不适用的全部对象的谓词，逐物看都有相同的适用范围。

~~~text
∀(O : 𝒰) (overFiveGrams : O → Prop) . (∃(q : O → Prop) . ∀(x : O) . q(x) ↔ ¬overFiveGrams(x)) ∧ (∀(q, r : O → Prop) . (∀(x : O) . q(x) ↔ ¬overFiveGrams(x)) ⟶ (∀(x : O) . r(x) ↔ ¬overFiveGrams(x)) ⟶ (∀(x : O) . q(x) ↔ r(x)))
~~~

**范围**　这里容许对谓词取否定，唯一性只说逐物同真同假。

## 绿色属于颜色而排斥红色

[第五章第 201–204 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=215>)

> No monochromatic patch can be both red and green

第 202 页用绿色和有颜色说明，一项较确定的性质同较宽的那一类之间有后承关系，同类中较确定的性质彼此间又有排斥关系。下一页举出同一单色色块不会既红且绿。

### 3877

例证　[`determinateGreenAndColor`](../../PhilosophyLean/Brandom.lean#L1898)

取一块绿色的单色色样。绿色使它有颜色，同时排斥红色。因此有色并不一概是红，绿和红却不能同属这块色样。

~~~text
∀(O : 𝒰) (green, red, colored : O → Prop) . (∀(x : O) . green(x) ⟶ colored(x)) ⟶ (∀(x : O) . green(x) ⟶ ¬red(x)) ⟶ (∃(x : O) . green(x)) ⟶ (∃(x : O) . colored(x) ∧ ¬red(x)) ∧ ¬(∃(x : O) . green(x) ∧ red(x)) ∧ ¬(∀(x : O) . colored(x) ⟶ red(x))
~~~

**范围**　第 202 至 203 页用从较确定的性质到其所属大类的后承，以及同类各项的排斥，说明确定性所带的模态联系。这里只按同处同一条件下的单色读。

## 词汇未能说出的事实和人类出现以前的日落

[第五章第 208–210 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=221>)

> there were sunsets

布兰顿先举昨天股市下跌的事实，认为仅靠物理学的词汇说不出来。接着用日落说明，解释「对人有愉悦之美」须提到人的感受，判定很久以前的一次日落具有这种性质却不要求当时真有人感到愉悦。

### 3878

概念与条件　[`factsBeyondAGivenVocabulary`](../../PhilosophyLean/Brandom.lean#L1909)

若每套给出的词汇都有它说不出的事实，便没有一套能把事实全说尽。依布兰顿的例子，昨天股市下跌、共和党在司法提名表决上的策略失误都不能只用物理学的词说出。凡能说出其中一件的词汇，就都不能把所说的事实全译入物理学语言。

~~~text
∀(V, F : 𝒰) (states : V → F → Prop) (physics : V) (marketFall, politicalBlunder : F) . (∀(v : V) . ∃(f : F) . ¬states(v,f)) ⟶ ¬states(physics,marketFall) ⟶ ¬states(physics,politicalBlunder) ⟶ ¬(∃(v : V) . ∀(f : F) . states(v,f)) ∧ (∀(u : V) . states(u,marketFall) ∨ states(u,politicalBlunder) ⟶ ¬(∀(f : F) . states(u,f) ⟶ states(physics,f)))
~~~

**范围**　具体哪一件事实说不出，可以随给出的词汇而变。第 208 页还指出，要把量词倒过来，说有一件事实在任何可能词汇中都说不出，得先交代怎样对所有可能词汇量化。

### 3879

例证　[`beautyBeforeHumanObservers`](../../PhilosophyLean/Brandom.lean#L1924)

按布兰顿的定义，理解「对人有愉悦之美」就须懂得愉悦。取人类出现以前的一次日落，若有人观看就会感到愉悦，依定义它就有这种美。那时尚无人类，当然没有人真在当时感到愉悦。

~~~text
∀(S, A, T : 𝒰) (atTime : S → T) (beautiful, wouldPlease : S → Prop) (human, feelsHumanPleasure : A → T → Prop) (graspsBeauty, graspsPleasure : A → Prop) (sunset : S) . (∀(s : S) . beautiful(s) ↔ wouldPlease(s)) ⟶ (∀(a : A) . graspsBeauty(a) ⟶ graspsPleasure(a)) ⟶ (∀(a : A) (t : T) . feelsHumanPleasure(a,t) ⟶ human(a,t)) ⟶ wouldPlease(sunset) ⟶ (∀(a : A) . ¬human(a,atTime(sunset))) ⟶ ¬(∃(a : A) . graspsBeauty(a) ∧ ¬graspsPleasure(a)) ∧ (∃(s : S) . beautiful(s) ∧ ¬(∃(a : A) . feelsHumanPleasure(a,atTime(s))))
~~~

**范围**　前一项依赖说理解概念所需的本领。后一项只看这次日落以及当时有没有人感到愉悦。wouldPlease 已包含假如有人观看这一条件。

## 陈述应合于事实，事实变化时陈述也要相应变化

[第五章第 210–212 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=223>)

> epistemic tracking of facts by claimings

第 210 至 211 页把两种要求连起来。陈述是否恰当，要看它承担的推论后果、排斥的内容，能否同所说事实的后果和排斥相应。可靠地追踪还须看，假如事实有别，陈述会怎样跟着改变。

### 3880

概念与条件　[`agreementAboutConsequencesAndExclusions`](../../PhilosophyLean/Brandom.lean#L1944)

把各判断所要说的可能事实配定。两项陈述若说同一事实，又各自符合后承与排斥相应的要求，就在对其余各项承担哪些后果、排除哪些资格上相合。

~~~text
∀(C, F : 𝒰) (expresses : C → F) (commits, precludes : C → C → Prop) (requires, excludes : F → F → Prop) (p, q : C) . linesUp(expresses,commits,precludes,requires,excludes,p) ⟶ linesUp(expresses,commits,precludes,requires,excludes,q) ⟶ expresses(p) = expresses(q) ⟶ (∀(r : C) . (commits(p,r) ↔ commits(q,r)) ∧ (precludes(p,r) ↔ precludes(q,r)))
~~~

**范围**　linesUp 分别对齐陈述所引出的承诺与事实的必然后果、陈述所排除的资格与事实的排斥。第 211 页把这种符合当作要求，本式只考察要求得到满足时的后果。

### 3881

推论　[`followingAChangeInTheFact`](../../PhilosophyLean/Brandom.lean#L1956)

设实际和所作假设下的陈述都合于各自的事实，且用于观察差别的第三项内容固定。若一项必然后果原先有而后来没有，相应的承诺也须原先有而后来没有，两次所作陈述遂有别。

~~~text
∀(C, F : 𝒰) (expresses : C → F) (commits, precludes : C → C → Prop) (requires, excludes : F → F → Prop) (p, q, r : C) . linesUp(expresses,commits,precludes,requires,excludes,p) ⟶ linesUp(expresses,commits,precludes,requires,excludes,q) ⟶ requires(expresses(p),expresses(r)) ⟶ ¬requires(expresses(q),expresses(r)) ⟶ commits(p,r) ∧ ¬commits(q,r) ∧ p ≠ q
~~~

**范围**　追踪关心陈述怎样随着事实改变。两个场合都能符合是所用条件，单凭眼前说对了还得不到这项保证。

### 3882

推论　[`failureToTrackAnExclusion`](../../PhilosophyLean/Brandom.lean#L1968)

若原陈述同事实对得上，后来事实已容许同某项并存，陈述却沿用原来对这一项的排斥，后来那次陈述就不再符合其事实。

~~~text
∀(C, F : 𝒰) (expresses : C → F) (commits, precludes : C → C → Prop) (requires, excludes : F → F → Prop) (p, q, r : C) . linesUp(expresses,commits,precludes,requires,excludes,p) ⟶ excludes(expresses(p),expresses(r)) ⟶ ¬excludes(expresses(q),expresses(r)) ⟶ (precludes(p,r) ⟶ precludes(q,r)) ⟶ ¬linesUp(expresses,commits,precludes,requires,excludes,q)
~~~

**范围**　着眼于具体一项排斥有没有相应改变，照第 211 页解释「相应地不同」的要求。

## 说样品是纯铜时承诺的和不能同时承认的判断

[第五章第 198、203–204、210–214 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=210>)

> denser than water

第 198 页以纯铜为例，说到样品的密度，也说到样品不能同时是电绝缘体。按第 211 页的要求，要是陈述切合事实，陈述在推论中所承诺和排除的内容，就要同这些可能和不可能相应。

### 3883

例证　[`copperDenserThanWater`](../../PhilosophyLean/Brandom.lean#L1979)

依第 198 页例 2，若样品是纯铜，它的密度就会比水大。若有关样品的陈述恰与事实的后果相应，承担「这是纯铜」的承诺就还得承担「它的密度比水大」。

~~~text
∀(C, W : 𝒰) (expresses : C → W → Prop) (commits, precludes : C → C → Prop) (requires, excludes : (W → Prop) → (W → Prop) → Prop) (undertakes : C → Prop) (pureCopper, denserThanWater : C) . linesUp(expresses,commits,precludes,requires,excludes,pureCopper) ⟶ (∀(f, g : W → Prop) . requires(f,g) ↔ (∀(w : W) . f(w) ⟶ g(w))) ⟶ (∀(w : W) . expresses(pureCopper,w) ⟶ expresses(denserThanWater,w)) ⟶ (∀(p, q : C) . undertakes(p) ⟶ commits(p,q) ⟶ undertakes(q)) ⟶ commits(pureCopper,denserThanWater) ∧ (undertakes(pureCopper) ⟶ undertakes(denserThanWater))
~~~

**范围**　用同一样品的可能情形来说明后果。由物质的性质到判断的承诺，另用到第 211 页的符合要求和承担判断要承担其后果这一条。

### 3884

概念与条件　[`copperAndInsulation`](../../PhilosophyLean/Brandom.lean#L1994)

依第 198 页例 3，同一样品不可能既是纯铜又是电绝缘体。若「这是纯铜」这个判断所排除的资格同事实所排除的可能性相应，承担这一判断便排除了把同一样品判作电绝缘体的资格。

~~~text
∀(C, W : 𝒰) (expresses : C → W → Prop) (commits, precludes : C → C → Prop) (requires, excludes : (W → Prop) → (W → Prop) → Prop) (undertakes, entitled : C → Prop) (pureCopper, insulator : C) . linesUp(expresses,commits,precludes,requires,excludes,pureCopper) ⟶ (∀(f, g : W → Prop) . excludes(f,g) ↔ ¬(∃(w : W) . f(w) ∧ g(w))) ⟶ (∀(w : W) . expresses(pureCopper,w) ⟶ ¬expresses(insulator,w)) ⟶ (∀(p, q : C) . undertakes(p) ⟶ precludes(p,q) ⟶ ¬entitled(q)) ⟶ precludes(pureCopper,insulator) ∧ (undertakes(pureCopper) ⟶ ¬entitled(insulator))
~~~

**范围**　把第 211 页客观的不相容与对说话者所作的规范评定接起来。后一项说他没有资格同时作出什么判断，至于后来实际上怎样说，还要另看。

## 由坩埚的热度说到说明推论与查明规律

[第五章第 198、205–206、210–215 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=226>)

> Rectifying concepts

第 198 页例 1 说，够熔铜的温度也够熔铝。说出这项联系，既有说话人所认可的推论，也有他所说的客观联系。章末说，经验探究所得的证据同时关系到怎样订正概念、判定事实和确立规律。

### 3866

例证　[`modalUtteranceAndObjectiveConsequence`](../../PhilosophyLean/Brandom.lean#L150)

说坩埚中足以熔铜的温度也足以熔铝，按表达主义的读法便认可了相应的推论。再依原例的化学规律，就没有热度足以熔铜而不足以熔铝的情形。凡与热度足以熔铝不相容的条件，也同热度足以熔铜不相容。

~~~text
∀(U, C, H : 𝒰) (asserts : U → C → Prop) (endorses : U → C → C → Prop) (holds : C → H → Prop) (law, heatForCopper, heatForAluminum : C) (u : U) . asserts(u,law) ⟶ (∀(v : U) . asserts(v,law) ⟶ endorses(v,heatForCopper,heatForAluminum)) ⟶ (∀(h : H) . holds(heatForCopper,h) ⟶ holds(heatForAluminum,h)) ⟶ endorses(u,heatForCopper,heatForAluminum) ∧ ¬(∃(h : H) . holds(heatForCopper,h) ∧ ¬holds(heatForAluminum,h)) ∧ (∀(p : C) . ¬(∃(h : H) . holds(p,h) ∧ holds(heatForAluminum,h)) ⟶ ¬(∃(h : H) . holds(p,h) ∧ holds(heatForCopper,h)))
~~~

**范围**　第 205 至 206 页分开语用和语义说明。客观后承取自第 198 页例 1，另作前提。第 214 页还要求说明经验探究怎样做到可靠追踪。

## 以肉眼辨不出色差为判准时的传递性问题

[第六章第 216–217 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=229>)

> transitivity notoriously fails

要说出有几只狗、几个电子，得先懂得怎样再认同一只狗、同一个电子。第 216 至 217 页注 1 用色调说明，把肉眼辨不出来当作色调相同的判准，会遇到传递性的问题。

### 3885

推论　[`indistinguishableShades`](../../PhilosophyLean/Brandom.lean#L2073)

若甲乙之间、乙丙之间各自辨不出色差，甲丙之间却能辨出，就不能给各色样配定色调，把辨不出差别恰好解释为色调相同。

~~~text
∀(P, S : 𝒰) (indistinct : P → P → Prop) (a, b, c : P) . indistinct(a,b) ⟶ indistinct(b,c) ⟶ ¬indistinct(a,c) ⟶ ¬(∃(shade : P → S) . ∀(x, y : P) . indistinct(x,y) ↔ shade(x) = shade(y))
~~~

**范围**　颜色的同一若按相等来读，就服从传递性。这里从注 1 所说的传递失败直接推演。

## 一千万只小猫与一次乘机往返

[第六章第 218–221 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=232>)

> All kittens are cats

例 1 至 3 从美国至少有一千万只小猫推出至少有一千万只猫。例 4 至 7 换到航空公司的客运数，鲍勃从匹兹堡飞到旧金山再返回，按航段算两名旅客。这里的目的地同第一章不同。

### 3886

推论　[`countingKittensAsCats`](../../PhilosophyLean/Brandom.lean#L2046)

若小猫都属猫，两只小猫按猫判作同一只时也算同一只小猫，原来选出的 n 只不同小猫就可原数作 n 只不同的猫。

~~~text
∀(O : 𝒰) (kitten, cat : O → Prop) (sameKitten, sameCat : O → O → Prop) (n : ℕ) . (∀(x : O) . kitten(x) ⟶ cat(x)) ⟶ (∀(x, y : O) . kitten(x) ⟶ kitten(y) ⟶ sameCat(x,y) ⟶ sameKitten(x,y)) ⟶ (∃(pick : Fin(n) → O) . (∀(i : Fin(n)) . kitten(pick(i))) ∧ (∀(i, j : Fin(n)) . sameKitten(pick(i),pick(j)) ⟶ i = j)) ⟶ (∃(pick : Fin(n) → O) . (∀(i : Fin(n)) . cat(pick(i))) ∧ (∀(i, j : Fin(n)) . sameCat(pick(i),pick(j)) ⟶ i = j))
~~~

**范围**　令 n 为一千万即第 220 页例 1 至 3。保住数目还用到猫的判准不会把两只不同的小猫并为一只。

### 3887

例证　[`procyonAndLotor`](../../PhilosophyLean/Brandom.lean#L2060)

去程的 Procyon 与回程的 Lotor 是不同的旅客，乘机人却同是鲍勃。由旅客查人会有两项落在同一人身上，单凭人也就无法一一查回原来的旅客。

~~~text
∀(J, P : 𝒰) (traveler : J → P) (procyon, lotor : J) (bob : P) . procyon ≠ lotor ⟶ traveler(procyon) = bob ⟶ traveler(lotor) = bob ⟶ ¬(∀(x, y : J) . traveler(x) = traveler(y) ⟶ x = y) ∧ ¬(∃(passenger : P → J) . ∀(j : J) . passenger(traveler(j)) = j)
~~~

**范围**　这里用不到吉奇关于同一性表达式不完整的主张。对人数下限的推断少了上一例保住互异的条件。

## 给小猫取名和给雕像、黏土取名

[第六章第 221–224、228–229 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=234>)

> we have named Paws

当初叫作 Paws 的小猫长大了，还是那只叫 Archie 的猫。第 222 页又把吉巴德的例子改写为，黏土和雕像在模具里一起成形，后来一起焚毁。重塑成球的假设才显出两者存续条件有别。

### 3888

例证　[`pawsAndArchie`](../../PhilosophyLean/Brandom.lean#L2083)

给幼猫取的名字 Paws 和 Archie 若指同一只猫，幼年时称它为小猫，后来 Archie 已过幼龄而仍活着，那么幼年时的 Archie 也是小猫，后来的 Paws 也仍活着而不再是小猫。

~~~text
∀(N, O, T : 𝒰) (ref : N → O) (kitten, alive : O → T → Prop) (paws, archie : N) (young, later : T) . ref(paws) = ref(archie) ⟶ kitten(ref(paws),young) ⟶ ¬kitten(ref(archie),later) ⟶ alive(ref(archie),later) ⟶ kitten(ref(archie),young) ∧ ¬kitten(ref(paws),later) ∧ alive(ref(paws),later) ∧ young ≠ later
~~~

**范围**　第 222 页把取名时用来固定所指的描述同固定下来的所指分开。名字的所指在这里保持不变。

### 3889

例证　[`lumplAndGoliath`](../../PhilosophyLean/Brandom.lean#L2095)

黏土 Lumpl 与雕像 Goliath 的实际时空历程逐处重合。若重塑成球仍在是一项可按严格同一替换的性质，黏土有它而雕像没有，便可据此区分两者。实际历程重合也就不足以判作同一。

~~~text
∀(O, T, L : 𝒰) (position : O → T → L → Prop) (survivesBall : O → Prop) (lumpl, goliath : O) . (∀(t : T) (l : L) . position(lumpl,t,l) ↔ position(goliath,t,l)) ⟶ survivesBall(lumpl) ⟶ ¬survivesBall(goliath) ⟶ lumpl ≠ goliath ∧ ¬(∀(a, b : O) . (∀(t : T) (l : L) . position(a,t,l) ↔ position(b,t,l)) ⟶ a = b)
~~~

**范围**　实际位置关系也记下焚毁以后两者都不在。将 P4 写成对象的性质，已经采纳了布兰顿用来反驳强跨类同一的一步。

### 3890

概念与条件　[`substitutionForPersistenceClaims`](../../PhilosophyLean/Brandom.lean#L166)

若同指代换在某些假设下适用于「仍会存在」，又能从其中指出一个假设，使前一名称下的对象会存续而后一名称下的不会，就可以排除两名同指。

~~~text
∀(N, O, H : 𝒰) (ref : N → O) (wouldRemain : N → H → Prop) (admitted : H → Prop) (a, b : N) . (∀(h : H) (x, y : N) . admitted(h) ⟶ ref(x) = ref(y) ⟶ wouldRemain(x,h) ⟶ wouldRemain(y,h)) ⟶ (∃(h : H) . admitted(h) ∧ wouldRemain(a,h) ∧ ¬wouldRemain(b,h)) ⟶ ref(a) ≠ ref(b)
~~~

**范围**　wouldRemain 先放在名称层面。要分别用于未乘机的 P1、改塑成球的 P4，须先把那个假设放在准许替换的范围内。

## 给辨认同一对象的性质再加一项

[第六章第 224–225 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=237>)

> a never-ending oscillating

LL1 许可从一有某性质而另一没有，判为并非同一个 K。第 225 页说，原性质适用 LL1，合取一项后可能不再适用，再合取又可能恢复。不能凭一次失效就说这个性质对同一性一概无关。

### 3891

概念与条件　[`conjoiningFurtherProperties`](../../PhilosophyLean/Brandom.lean#L2106)

照第 225 页设想，LL1 对 p 成立，对 p 与 q 的合取失效，再合取 r 后又成立。在中间失效的一例里，甲乙按 K 的标准算作同一个，甲兼有 p 和 q，乙却没有兼具。由头一步知乙缺 q。由末一步知甲一定缺 r，否则原来的反例就会照样使末一步失效。

~~~text
∀(A : 𝒰) (sameK : A → A → Prop) (p, q, r : A → Prop) . (∀(a, b : A) . p(a) ⟶ ¬p(b) ⟶ ¬sameK(a,b)) ⟶ (∃(a, b : A) . sameK(a,b) ∧ p(a) ∧ q(a) ∧ ¬(p(b) ∧ q(b))) ⟶ (∀(a, b : A) . p(a) ∧ q(a) ∧ r(a) ⟶ ¬(p(b) ∧ q(b) ∧ r(b)) ⟶ ¬sameK(a,b)) ⟶ ¬(∀(a, b : A) . p(a) ∧ q(a) ⟶ ¬(p(b) ∧ q(b)) ⟶ ¬sameK(a,b)) ∧ (∃(a, b : A) . sameK(a,b) ∧ p(a) ∧ q(a) ∧ ¬q(b) ∧ ¬r(a))
~~~

**范围**　沿用第 224 页 LL1 的方向。甲有而乙没有相应性质，才据此否定是同一个 K。这里只查所设想的一轮变化对原来反例的要求。

## 第 228 页注 14 的普通描述和倾向谓词

[第六章第 226–228 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=240>)

> For any particular SD predicate

说硬币是铜的，已承担它受热、被金刚石刮擦时会怎样。正文由普通描述上的不可分辨，推向它们所蕴涵的倾向上的不可分辨。注 14 说每项倾向都能配到一项足以推出它的普通描述。用这一办法逐物作推论，还须看该物究竟符合哪项描述。

### 3892

概念与条件　[`sufficientPredicateForADisposition`](../../PhilosophyLean/Brandom.lean#L2119)

注 14 许诺每项倾向都有某个普通描述足以推出它。若乙没有这项倾向，凡足以推出它的普通描述就都不适用于乙。若甲乙在普通描述上相合，这些描述也都不适用于甲。

~~~text
∀(O, P, D : 𝒰) (ordinary : O → P → Prop) (disposed : O → D → Prop) (x, y : O) (d : D) . (∀(e : D) . ∃(p : P) . ∀(z : O) . ordinary(z,p) ⟶ disposed(z,e)) ⟶ (∀(p : P) . ordinary(x,p) ↔ ordinary(y,p)) ⟶ ¬disposed(y,d) ⟶ (∃(p : P) . ∀(z : O) . ordinary(z,p) ⟶ disposed(z,d)) ∧ (∀(p : P) . (∀(z : O) . ordinary(z,p) ⟶ disposed(z,d)) ⟶ ¬ordinary(x,p) ∧ ¬ordinary(y,p))
~~~

**范围**　能取到一个充分的描述，还须看它合不合于眼前这件东西。要从甲有某倾向推到乙也有，沿这条路走，就得找到一项确实合于甲的充分描述。

### 3893

推论　[`sufficientDescriptionAtEachInstance`](../../PhilosophyLean/Brandom.lean#L2132)

若每当一件东西具有某项倾向，总有一项它确实符合的普通描述足以推出这项倾向，那么普通描述逐项一致的两物，所具有的倾向也逐项一致。

~~~text
∀(O, P, D : 𝒰) (ordinary : O → P → Prop) (disposed : O → D → Prop) (x, y : O) . (∀(z : O) (d : D) . disposed(z,d) ⟶ (∃(p : P) . ordinary(z,p) ∧ (∀(u : O) . ordinary(u,p) ⟶ disposed(u,d)))) ⟶ (∀(p : P) . ordinary(x,p) ↔ ordinary(y,p)) ⟶ (∀(d : D) . disposed(x,d) ↔ disposed(y,d))
~~~

**范围**　演算先取对象和它已有的倾向，再取这件东西符合的充分描述。把这一步补进来，才可沿着原来相合的描述作双向移用。

### 3894

例证　[`heatingAndScratchingCopper`](../../PhilosophyLean/Brandom.lean#L2148)

若甲是铜币，乙与甲在是铜的这一点上相同，就可把铜的两项后果同时用于两物。按原例，二者加热到摄氏 1085 度都会熔，用锋利的金刚石刮擦都会留痕。

~~~text
∀(O : 𝒰) (copper, scratchedByDiamond : O → Prop) (meltsAtCelsius : O → ℕ → Prop) (coin, other : O) . (∀(z : O) . copper(z) ⟶ meltsAtCelsius(z,1085) ∧ scratchedByDiamond(z)) ⟶ copper(coin) ⟶ (copper(coin) ↔ copper(other)) ⟶ (meltsAtCelsius(coin,1085) ∧ meltsAtCelsius(other,1085)) ∧ (scratchedByDiamond(coin) ∧ scratchedByDiamond(other))
~~~

**范围**　这里已有适用的普通描述，直接使用第 227 页列出的后果。1085 度是这一例子的加热条件。

## 错过航班、改掉姓氏和更换部分

[第六章第 218、221、228–231 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=241>)

> loss of surname

第 228 页注 15 仍容许讨论哪些模态谓词可以据同指互换。下一页从乘机和改姓看两种计数的条件，再把这一步用于以部分之和规定「对象」的方案。第 231 页讨论特定材料可能构成什么时，保留了构成与同一的区别。

### 3895

例证　[`missingTheFlight`](../../PhilosophyLean/Brandom.lean#L2160)

若错过航班，鲍勃还在，该趟旅客 Procyon 却不在了。只晚起飞十分钟，Procyon 仍在。若准许在错过航班的假设下据同指换名，便能判两者不同指。若仍坚持同指，就得限制这种换名。

~~~text
∀(N, O, H : 𝒰) (ref : N → O) (remains : N → H → Prop) (allowed : H → Prop) (bob, procyon : N) (miss, delay : H) . (∀(h : H) (x, y : N) . allowed(h) ⟶ ref(x) = ref(y) ⟶ remains(x,h) ⟶ remains(y,h)) ⟶ remains(bob,miss) ⟶ ¬remains(procyon,miss) ⟶ remains(procyon,delay) ⟶ miss ≠ delay ∧ (allowed(miss) ⟶ ref(bob) ≠ ref(procyon)) ∧ (ref(bob) = ref(procyon) ⟶ ¬allowed(miss))
~~~

**范围**　第 221 页 P1 说鲍勃从未乘机从匹兹堡到旧金山，注 8 另举晚起飞十分钟。这里从第 229 页取错过航班的说法，并依第 228 页注 15 交代换名所需的条件。

### 3896

例证　[`bobAndTheSurnameCriterion`](../../PhilosophyLean/Brandom.lean#L2172)

若鲍勃改用单名而不再有姓，他仍是原来那个人，却不再落在按姓氏归并的单位之下。承认这种持存条件可以同指代换，就可判明两项所指有别。

~~~text
∀(N, O, H : 𝒰) (ref : N → O) (remains : N → H → Prop) (allowed : H → Prop) (hasSurname : H → Prop) (person, surperson : N) (losesSurname : H) . (∀(h : H) (x, y : N) . allowed(h) ⟶ ref(x) = ref(y) ⟶ remains(x,h) ⟶ remains(y,h)) ⟶ (∀(h : H) . remains(surperson,h) ⟶ hasSurname(h)) ⟶ allowed(losesSurname) ⟶ remains(person,losesSurname) ⟶ ¬hasSurname(losesSurname) ⟶ ¬remains(surperson,losesSurname) ∧ ref(person) ≠ ref(surperson)
~~~

**范围**　按第 218 页的设定，同姓者同算一个 surperson。第 229 页先谈改姓，再谈完全不用姓。本式取后一种假设。

### 3897

例证　[`dispersalAndReplacementOfParts`](../../PhilosophyLean/Brandom.lean#L2185)

把各部分分散，部分之和照旧，原来的物件却可能毁掉。换入同种的一个部分，物件可以照旧，原来那些部分的和却变了。两种持存条件各有另一种保不住的情形，物件同部分之和也有别。

~~~text
∀(O, H : 𝒰) (remains : O → H → Prop) (whole, sum : O) (disperse, replace : H) . remains(sum,disperse) ⟶ ¬remains(whole,disperse) ⟶ remains(whole,replace) ⟶ ¬remains(sum,replace) ⟶ whole ≠ sum ∧ ¬(∀(h : H) . remains(sum,h) ⟶ remains(whole,h)) ∧ ¬(∀(h : H) . remains(whole,h) ⟶ remains(sum,h))
~~~

**范围**　取第 231 页所说能经受这种替换的物件。布兰顿对分子换掉一个电子后是否仍为同一分子特意有所保留。

## 外延性的两种要求和倾向词的用法

[第一章第 71–73 页，参看第六章第 226、232–233 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=244>)

> fragile or water-soluble

第 232 至 233 页区分两种外延性。按第一种要求，换同指名称不改变判断。按第二种要求，当前世界的事实已经决定适用与否。布兰顿用易碎、溶于水等倾向词说明可以接受前一要求而仍须考虑别的可能情形。

### 3898

例证　[`fragilityAndCoreference`](../../PhilosophyLean/Brandom.lean#L177)

在相同的考察范围内，换同指名称说「若轻击便会碎」，判断照旧。若有轻击而未碎的容许情形，换名以后也仍是反例。

~~~text
∀(N, O, W : 𝒰) (ref : N → O) (lightlyStruck, breaks : O → W → Prop) (a, b : N) . ref(a) = ref(b) ⟶ ((∀(w : W) . lightlyStruck(ref(a),w) ⟶ breaks(ref(a),w)) ↔ (∀(w : W) . lightlyStruck(ref(b),w) ⟶ breaks(ref(b),w))) ∧ ((∃(w : W) . lightlyStruck(ref(a),w) ∧ ¬breaks(ref(a),w)) ⟶ ¬(∀(w : W) . lightlyStruck(ref(b),w) ⟶ breaks(ref(b),w)))
~~~

**范围**　用第 226 页对易碎的说明举例。这里把轻击、破碎当作同一对象在有关情形下的性质，承认第一种外延性。

### 3899

概念与条件　[`fragilityBeyondThePresentWorld`](../../PhilosophyLean/Brandom.lean#L2196)

若对同一物的两份说明在指定的本地事实上相合，一份里轻击总会碎，另一份里却有轻击未碎的可能，便不能仅凭这些本地事实判定这一倾向。

~~~text
∀(M, W : 𝒰) (sameLocalFacts : M → M → Prop) (hit, breaks : M → W → Prop) (a, b : M) . sameLocalFacts(a,b) ⟶ (∀(w : W) . hit(a,w) ⟶ breaks(a,w)) ⟶ (∃(w : W) . hit(b,w) ∧ ¬breaks(b,w)) ⟶ ¬(∀(m, n : M) . sameLocalFacts(m,n) ⟶ ((∀(w : W) . hit(m,w) ⟶ breaks(m,w)) ↔ (∀(w : W) . hit(n,w) ⟶ breaks(n,w))))
~~~

**范围**　第 233 页的第二种外延性要求只由此世界的事实决定。这里把能保全所说的本地事实而改变虚拟条件的情形作为前提，须另外说明怎样划出这些事实。

## 回到两种图景的同指解释

[第一章第 62、77–80 页，参看第六章第 228–229、234–235 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=246>)

> manifest image

第六章末尾把持存判准接回第一章。若日常图景的所指在科学图景中也都可指明，至少有些同一式看来就要跨过不同的个体化条件。两边在同一假设下对事物能否存续说法有别，还须回到第 228 页注 15 对替换范围的限定。两种主张若相冲突，布兰顿选择保留塞拉斯对范畴的解释。

### 3900

推论　[`collisionOfTheTwoKantianThemes`](../../PhilosophyLean/Brandom.lean#L2211)

取一个日常词项，假定它和每一个科学词项在持存条件上都有差别。在准许同指替换的情形中，同指项所说的东西必须同存同亡。要保住同指要求，就得为这个日常词找到一个同指的科学词，二者的每一项持存差异都在准许替换的范围之外。若每个科学词和这个日常词之间都还有一项持存差异落在准许替换的范围内，同指要求就不能成立。

~~~text
∀(N, O, H : 𝒰) (manifest, scientific : N → Prop) (ref : N → O) (remains : N → H → Prop) (admitted : H → Prop) (m : N) . manifest(m) ⟶ (∀(h : H) (u, v : N) . admitted(h) ⟶ ref(u) = ref(v) ⟶ remains(u,h) ⟶ remains(v,h)) ⟶ (∀(s : N) . scientific(s) ⟶ (∃(h : H) . dividesOnSurvival(remains,m,s,h))) ⟶ ((∀(v : N) . manifest(v) ⟶ (∃(s : N) . scientific(s) ∧ ref(v) = ref(s))) ⟶ (∃(s : N) . scientific(s) ∧ ref(m) = ref(s) ∧ (∃(h : H) . dividesOnSurvival(remains,m,s,h) ∧ ¬admitted(h)) ∧ (∀(h : H) . dividesOnSurvival(remains,m,s,h) ⟶ ¬admitted(h)))) ∧ ((∀(s : N) . scientific(s) ⟶ (∃(h : H) . dividesOnSurvival(remains,m,s,h) ∧ admitted(h))) ⟶ ¬(∀(v : N) . manifest(v) ⟶ (∃(s : N) . scientific(s) ∧ ref(v) = ref(s))))
~~~

**范围**　N 只收确有所指的词项。两项在同一假设下说到的东西一存一亡，就记为一处持存差异。布兰顿在第 234 页把这种反证用回第一章。第 228 页注 15 所留的余地，正在于同指替换的范围应划在哪里。

## 用「例示三角性」给三角形的东西分类

[第七章第 238–239、263–264 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=251>)

> ground-level classifications

布兰顿引塞拉斯谈从形容词构成抽象名词，接着设想按伯格曼的意思，先学会对三角形的东西说「例示三角性」。若初学者就这样给东西分类，这一整串话已经在起谓词的作用。第 264 页重提此例，转而考察懂得「三角性」的构词和用法需要什么。

### 3902

例证　[`bergmannianClassification`](../../PhilosophyLean/Brandom.lean#L2454)

初学者会对三角形的东西说「例示三角性」，还不会说「是三角形的」。若前一说法同后一说法等值，以这种方式正确应用它就已在作基本分类，那么他已经有一个起这作用的表达，尽管用的字眼不同。

~~~text
∀(A, E : 𝒰) (responds, classifies : A → E → Prop) (equivalent : E → E → Prop) (a : A) (long, short : E) . responds(a,long) ⟶ ¬responds(a,short) ⟶ equivalent(long,short) ⟶ (∀(e : E) . responds(a,e) ⟶ equivalent(e,short) ⟶ classifies(a,e)) ⟶ (∃(e : E) . e ≠ short ∧ classifies(a,e) ∧ equivalent(e,short))
~~~

**范围**　第 239 页把「例示三角性」整个看作起谓词作用的表达。要懂得其中的抽象名词还得会做下条所说的事。

### 3918

推论　[`dependenceOfPropertyTalk`](../../PhilosophyLean/Brandom.lean#L2441)

说到例示关系而懂得其中的「三角性」，就得会用相应谓词分类。若可以学会分类而还没有学会用这个名词，便可见懂得例示说法有所依赖，反过来的依赖不成立。

~~~text
∀(A : 𝒰) (classifies, understandsNominalization, usesExemplification : A → Prop) . (∀(a : A) . usesExemplification(a) ⟶ understandsNominalization(a)) ⟶ (∀(a : A) . understandsNominalization(a) ⟶ classifies(a)) ⟶ (∃(a : A) . classifies(a) ∧ ¬understandsNominalization(a)) ⟶ (∀(a : A) . usesExemplification(a) ⟶ classifies(a)) ∧ ¬(∀(a : A) . classifies(a) ⟶ usesExemplification(a))
~~~

**范围**　这里把可能的学习阶段纳入考察。两句话用来断定的内容相同，是布兰顿同意伯格曼的地方。

## 从提到英语词到用英语词举例

[第七章第 239、242、244 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=251>)

> even if the English language had

布兰顿复述塞拉斯给卡尔纳普提出的翻译困难。若英语从未出现，「三角性是一种性质」仍旧为真，提到英语词 triangular 的那句却受影响。塞拉斯给表达式加点引号，用它示范一类用法。「•triangular•」是个普通名词，可以说德语的 dreieckig 是其中一员。

### 3903

例证　[`triangularWithoutEnglish`](../../PhilosophyLean/Brandom.lean#L2244)

在没有英语的情形下，只要德语 dreieckig 在用，起着英语 triangular 所示的作用，又凡起这作用的在用表达都是形容词，就有这样的形容词，却找不到那一个在用的英语词。

~~~text
∀(E : 𝒰) (inUse, adjective : E → Prop) (sameRole : E → E → Prop) (triangular, dreieckig : E) . ¬inUse(triangular) ⟶ inUse(dreieckig) ⟶ sameRole(dreieckig,triangular) ⟶ (∀(e : E) . inUse(e) ⟶ sameRole(e,triangular) ⟶ adjective(e)) ⟶ (∃(e : E) . inUse(e) ∧ sameRole(e,triangular) ∧ adjective(e)) ∧ ¬(∃(e : E) . inUse(e) ∧ e = triangular ∧ adjective(e))
~~~

**范围**　英语样本由作说明时的语言提供。第 244 页还提到另一种情形，连一个现实的语言社群也没有，这时要另谈可能的语言。

## 以点引号里的语词作分类的样本

[第七章第 242–244、250 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=255>)

> the conceptual role e plays in its home language

点引号里出现的是一个具体语词。知道这个词在本来语言中怎么用，才知道哪些表达式同它起一样的作用。布兰顿依塞拉斯的脚注举出进入语言、在语言内推论和由语言转入行动三种过渡，说明这里比较的是支配用法的规范。

### 3904

概念与条件　[`exampleAndExpressionType`](../../PhilosophyLean/Brandom.lean#L2255)

点引号里的语词用它所属的型来示范一种作用。换写一次，若样本所属的型没变，原来的型本身仍受这个普通名词统摄，其他型归不归它管也照旧。

~~~text
∀(T, E : 𝒰) (typeOf : T → E) (sameRole : E → E → Prop) (fallsUnder : E → T → Prop) . (∀(e : E) (t : T) . fallsUnder(e,t) ↔ sameRole(e,typeOf(t))) ⟶ (∀(e : E) . sameRole(e,e)) ⟶ (∀(t, u : T) . typeOf(t) = typeOf(u) ⟶ fallsUnder(typeOf(t),u) ∧ (∀(e : E) . fallsUnder(e,t) ↔ fallsUnder(e,u)))
~~~

**范围**　第 250 页注 19 说明，严格依塞拉斯的术语，所说的型是符号设计型。这里沿用布兰顿行文中较宽的说法。

### 3905

概念与条件　[`respectsOfFunctionalSimilarity`](../../PhilosophyLean/Brandom.lean#L2272)

若两词的推论规则相合，在什么情况下可以应用它们，或从应用它们到行动的规则却有一处不同，只看推论会把两词归在一起，同时看三种过渡就分开了。

~~~text
∀(E, N : 𝒰) (entry, inference, exitRule : E → N → Prop) (e, f : E) . (∀(n : N) . inference(e,n) ↔ inference(f,n)) ⟶ ((∃(n : N) . ¬(entry(e,n) ↔ entry(f,n))) ∨ (∃(n : N) . ¬(exitRule(e,n) ↔ exitRule(f,n)))) ⟶ ¬((∀(n : N) . inference(e,n) ↔ inference(f,n)) ⟶ (∀(n : N) . (entry(e,n) ↔ entry(f,n)) ∧ (inference(e,n) ↔ inference(f,n)) ∧ (exitRule(e,n) ↔ exitRule(f,n))))
~~~

**范围**　布兰顿说，同职要看在哪些方面比较。这里把脚注提到的三种过渡分别写出，结论以确有这种差别为条件。

### 3906

推论　[`roleEquivalenceAndClassification`](../../PhilosophyLean/Brandom.lean#L190)

起同样的作用若是等价关系，两种表达式同职，拿任何一种来示范都划出同一类。反过来，若所分的一类相同，第一种表达式本身就在第二种所示的一类里。

~~~text
∀(E : 𝒰) (sameRole : E → E → Prop) . (∀(e : E) . sameRole(e,e)) ⟶ (∀(e, f : E) . sameRole(e,f) ⟶ sameRole(f,e)) ⟶ (∀(e, f, g : E) . sameRole(e,f) ⟶ sameRole(f,g) ⟶ sameRole(e,g)) ⟶ (∀(e, f : E) . sameRole(e,f) ↔ (∀(g : E) . sameRole(g,e) ↔ sameRole(g,f)))
~~~

**范围**　归类只须用到表达式之间的关系。第 242 页另说可以借这个关系引进抽象单称词。

### 3907

推论　[`translatingTheIllustration`](../../PhilosophyLean/Brandom.lean#L2286)

若英语 triangular 与德语 dreieckig 同职，两边用点引号各自举例，说这一类表达式都是形容词，所得的判断彼此可推。

~~~text
∀(E : 𝒰) (role : E → E → Prop) (adjective : E → Prop) (triangular, dreieckig : E) . (∀(e : E) . role(e,e)) ⟶ (∀(e, f : E) . role(e,f) ⟶ role(f,e)) ⟶ (∀(e, f, g : E) . role(e,f) ⟶ role(f,g) ⟶ role(e,g)) ⟶ role(triangular,dreieckig) ⟶ ((∀(e : E) . role(e,triangular) ⟶ adjective(e)) ↔ (∀(e : E) . role(e,dreieckig) ⟶ adjective(e)))
~~~

**范围**　这里以两词同职为翻译条件。第 239 页提到的普通引号指明的是英语的那个词。

## 分配式单称词「狮子」和「兵」

[第七章第 247–250 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=260>)

> The pawn cannot castle

塞拉斯从 the lion 谈到 the pawn。把用这类单称词说的话换成复数说法，是为了说明它们怎样分指狮子和棋兵。布兰顿特意停下来区别两种复数说法。「狮子的毛色黄褐」容有例外，「兵不能参加王车易位」则要查什么样的棋步合乎规则。

### 3909

例证　[`tawnyLionsAndExceptions`](../../PhilosophyLean/Brandom.lean#L2321)

按「the lion 是黄褐色的」同「狮子是黄褐色的」互释的办法，若前句为真而有一头狮子并非黄褐色，复数说法仍成立，「每头狮子都是黄褐色的」却不成立。

~~~text
∀(A : 𝒰) (lion, tawny : A → Prop) (generic : (A → Prop) → (A → Prop) → Prop) (theLionTawny : Prop) . (theLionTawny ↔ generic(lion,tawny)) ⟶ theLionTawny ⟶ (∃(x : A) . lion(x) ∧ ¬tawny(x)) ⟶ generic(lion,tawny) ∧ ¬(∀(x : A) . lion(x) ⟶ tawny(x))
~~~

**范围**　第 248 页及第 249 页注 17 只指明通称可容例外。布兰顿还举蜉蝣为例，提醒读者不能径按多数解释。

### 3910

例证　[`castlingAndWoodenPawns`](../../PhilosophyLean/Brandom.lean#L2331)

棋规规定兵不能参加王车易位，却没有规定棋兵得用木料做。在分配式单称词 the pawn 的用法里，便可以说兵不能参加王车易位，不能照样说兵是木制的。实有的一枚木兵倒兼有这两项性质。

~~~text
∀(P : 𝒰) (pawn, mayCastle, wooden : P → Prop) (determinedByRole, supportsDST : (P → Prop) → Prop) . (∀(f : P → Prop) . supportsDST(f) ↔ determinedByRole(f)) ⟶ (∀(f : P → Prop) (p : P) . determinedByRole(f) ⟶ pawn(p) ⟶ f(p)) ⟶ determinedByRole((λ(p : P) . ¬mayCastle(p))) ⟶ ¬determinedByRole(wooden) ⟶ (∃(p : P) . pawn(p) ∧ wooden(p)) ⟶ supportsDST((λ(p : P) . ¬mayCastle(p))) ∧ ¬supportsDST(wooden) ∧ (∃(p : P) . pawn(p) ∧ wooden(p) ∧ ¬mayCastle(p))
~~~

**范围**　supportsDST 记哪项性质能按兵在棋局里的作用归给 the pawn。第 249 页还举了棋子不到一英寸高这种偶然的特征。

### 3911

推论　[`distributiveReferenceToPawns`](../../PhilosophyLean/Brandom.lean#L2346)

若「兵」分指的正是普通名词 pawn 所适用的棋子，两枚不同的兵已足以排除它只指某一枚棋子。若各兵的部分之和自身并非一枚兵，所分指的也不包括这个和。

~~~text
∀(O : 𝒰) (pawn, distributiveRef : O → Prop) (a, b, sum : O) . (∀(x : O) . distributiveRef(x) ↔ pawn(x)) ⟶ pawn(a) ⟶ pawn(b) ⟶ a ≠ b ⟶ ¬pawn(sum) ⟶ ¬distributiveRef(sum) ∧ ¬(∃(p : O) . ∀(x : O) . distributiveRef(x) ↔ x = p)
~~~

**范围**　第 249 至 250 页把分指同另取部分之和相比。这里写所指范围，至于怎样对它们作通称判断，要看所说的性质。

## 再以分配式单称词为样本

[第七章第 242、250–254 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=266>)

> Triangularity is a quality

第 253 至 254 页转引塞拉斯《抽象实体》。用 lion 做样本，所分的是普通名词。把整个 the lion 放入点引号，所分的就是分配式单称词。「三角性」的两个读法也要看里面举的是什么例子。

### 3912

概念与条件　[`lionAndTheLion`](../../PhilosophyLean/Brandom.lean#L2358)

lion 是普通名词，从它可构成分配式单称词 the lion。若同职表达保有这两种相应的语法地位，同 lion 同职的都是普通名词，同 the lion 同职的都是分配式单称词。

~~~text
∀(E : 𝒰) (commonNoun, distributiveTerm : E → Prop) (formDST : E → E) (role : E → E → Prop) (lion : E) . commonNoun(lion) ⟶ (∀(x : E) . commonNoun(x) ⟶ distributiveTerm(formDST(x))) ⟶ (∀(x, y : E) . role(x,y) ⟶ ((commonNoun(x) ↔ commonNoun(y)) ∧ (distributiveTerm(x) ↔ distributiveTerm(y)))) ⟶ (∀(x : E) . role(x,lion) ⟶ commonNoun(x)) ∧ (∀(x : E) . role(x,formDST(lion)) ⟶ distributiveTerm(x))
~~~

**范围**　先从普通名词构成 the lion，才把所成的整个单称词拿来另作样本。第 253 页将这个步骤同解释「狮性是一种类」的步骤分开。

### 3913

概念与条件　[`triangularityAtTwoLevels`](../../PhilosophyLean/Brandom.lean#L2370)

拿 triangular 来举例，同职项都是谓词，不是分配式单称词。先加点引号再冠以 the，用所得表达来举例，同职项都是分配式单称词，不是谓词。依这两类语法作用互斥的条件，两种样本就不能同职。

~~~text
∀(E : 𝒰) (predicative, dst : E → Prop) (dot, formThe : E → E) (role : E → E → Prop) (triangular : E) . predicative(triangular) ⟶ (∀(x : E) . dst(formThe(dot(x)))) ⟶ (∀(x : E) . predicative(x) ⟶ ¬dst(x)) ⟶ (∀(x, y : E) . role(x,y) ⟶ ((predicative(x) ↔ predicative(y)) ∧ (dst(x) ↔ dst(y)))) ⟶ (∀(x : E) . role(x,triangular) ⟶ predicative(x) ∧ ¬dst(x)) ∧ (∀(x : E) . role(x,formThe(dot(triangular))) ⟶ dst(x) ∧ ¬predicative(x)) ∧ ¬role(triangular,formThe(dot(triangular)))
~~~

**范围**　第 254 页的「三角性」第二义多了一层元语言。塞拉斯还把两义分配给函数和对象，布兰顿认为这一步仍难说明。

## 把「例示」另行命名和把「摹画」另行陈述

[第七章第 255–257 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=267>)

> Bradleyan regress

塞拉斯把伯格曼的主张同他所读的《逻辑哲学论》相比。说路德维希比古斯塔夫敏锐，伯格曼要提到两位当事者和他们所例示的关系。给「例示」再添一个名称，连接这些项仍需例示。另一种说法靠名字的排列摹画事实，若又用一句话陈述这种摹画关系，听者要懂这句话已得会把陈述同事实联系起来。

### 3914

推论　[`namingExemplificationAgain`](../../PhilosophyLean/Brandom.lean#L2394)

把路德维希、古斯塔夫和「比……敏锐」列在一起，还要说明这几项怎样联结。若把「例示」添到所列各项中又须说明它们怎样联结，添多少次都还要用这种关系。

~~~text
∀(T : 𝒰) (ludwig, gustav, subtler, exemplification : T) (needsTie : List(T) → Prop) . needsTie([ludwig,gustav,subtler]) ⟶ (∀(ts : List(T)) . needsTie(ts) ⟶ needsTie([exemplification] ++ ts)) ⟶ (∀(n : ℕ) . needsTie(nameNexus(exemplification,[ludwig,gustav,subtler],n)))
~~~

**范围**　有限次添名是对第 255 页后退论证的展开。反复添入的是同一个关系名。

### 3915

推论　[`picturingPresupposed`](../../PhilosophyLean/Brandom.lean#L2406)

若听懂那句明说摹画关系的话就得先领会陈述怎样摹画事实，而解释要生效又得先让听者懂得解释所用的话，便不能用这一句给还没有这种领会的听者奠定最初的理解。

~~~text
∀(A, S : 𝒰) (understands : A → S → Prop) (graspsPicturing : A → Prop) (explicit : S) (teaches : S → A → Prop) . (∀(a : A) . understands(a,explicit) ⟶ graspsPicturing(a)) ⟶ (∀(s : S) (a : A) . teaches(s,a) ⟶ understands(a,s)) ⟶ ¬(∃(a : A) . ¬graspsPicturing(a) ∧ teaches(explicit,a))
~~~

**范围**　第 256 页所说的循环牵涉先行理解。只考察依赖这项理解的那一种解说办法。

## 从「a 是绿的这件事是真的」推出「a 是绿的」

[第七章第 257–259 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=269>)

> that green a is true

布兰顿引塞拉斯《命名与言说》，先把「a 是绿的是个事实」换成「a 是绿的是真的」，随即要读者看我们由后一句作什么推论。作出这个推论才把论真同世界连起来。布兰顿说明这一诊断如何引出塞拉斯对述谓的解释。

### 3916

推论　[`fromAFactToGreen`](../../PhilosophyLean/Brandom.lean#L2418)

从说「a 是绿的」是个事实，先转到说它是真的，再推出「a 是绿的」。若这些推论可以接续，凭后一断言能推出的结论，也就能由最初的事实说法推出。

~~~text
∀(C : 𝒰) (statesFact, statesTrue : C → C) (mayInfer : C → C → Prop) (greenA : C) . (∀(p, q, r : C) . mayInfer(p,q) ⟶ mayInfer(q,r) ⟶ mayInfer(p,r)) ⟶ (∀(p : C) . mayInfer(statesFact(p),statesTrue(p))) ⟶ (∀(p : C) . mayInfer(statesTrue(p),p)) ⟶ mayInfer(statesFact(greenA),greenA) ∧ (∀(q : C) . mayInfer(greenA,q) ⟶ mayInfer(statesFact(greenA),q))
~~~

**范围**　塞拉斯把由说它真到说出原句这一步看作关键。这里在所取的推论范围内准许接续。

## Jumblese 中古斯塔夫姓名的字体和字号

[第七章第 259–262 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=273>)

> Script-MT-Bold

在布兰顿举的写法中，威尔弗里德和古斯塔夫两个名字排在一起，前者写得大，表示前者比后者敏锐。古斯塔夫的名字用特定字体书写，表示他是奥地利人。要再谈这字体，可以把字体名写成另一种字体，明说第一个字体在语言中的作用。

### 3917

例证　[`scriptAndItsName`](../../PhilosophyLean/Brandom.lean#L2429)

照第一种书写约定，以 Script-MT-Bold 写 Gustav，所说的是古斯塔夫为奥地利人。照第二种约定，以 Berlin Sans FB 写 Script-MT-Bold 这个名称，所说的是前一种字体有标示谓词的作用。两项读法合起来还原这两处书写所说的内容。

~~~text
∀(N, O, F : 𝒰) (ref : N → O) (fontName : F → N) (says : N → F → Prop) (austrian : O → Prop) (marksPredicate : F → Prop) (gustav : N) (scriptMTBold, berlinSansFB : F) . (∀(n : N) . says(n,scriptMTBold) ↔ austrian(ref(n))) ⟶ (∀(f : F) . says(fontName(f),berlinSansFB) ↔ marksPredicate(f)) ⟶ ((says(gustav,scriptMTBold) ∧ says(fontName(scriptMTBold),berlinSansFB)) ↔ (austrian(ref(gustav)) ∧ marksPredicate(scriptMTBold)))
~~~

**范围**　公式里的书写判断取所说内容的真值。第 261 页后一处所写的名字属于明说语言用法的元语言。

## 从形容词的用法学会谈性质

[第七章第 238、242–244、250、263–265 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=276>)

> PP-sufficiency claim

布兰顿赞同塞拉斯给出的学习途径。先学会用形容词，再用点引号举例，构成普通名词，再构成分配式单称词，便可以学会谈相应的性质。第 264 页所谓实践对实践的充分性，指已有的能力可以这样逐步扩展。

### 3919

概念与条件　[`elaboratingAPredicateUse`](../../PhilosophyLean/Brandom.lean#L2465)

若会用谓词就能拿它示范而用相应的普通名词，继而会用相应的分配式单称词，又能在归类时换用谈性质的说法，便可以把这三个步骤接成从用谓词到谈性质的同一套做法。

~~~text
∀(A, B, C, D : 𝒰) (illustrate : A → B) (distribute : B → C) (paraphrase : C → D) (predicateUse : A → Prop) (sortalUse : B → Prop) (dstUse : C → Prop) (propertyTalk : D → Prop) . (∀(a : A) . predicateUse(a) ⟶ sortalUse(illustrate(a))) ⟶ (∀(b : B) . sortalUse(b) ⟶ dstUse(distribute(b))) ⟶ (∀(c : C) . dstUse(c) ⟶ propertyTalk(paraphrase(c))) ⟶ (∃(elaborate : A → D) . ∀(a : A) . predicateUse(a) ⟶ elaborate(a) = paraphrase(distribute(illustrate(a))) ∧ propertyTalk(elaborate(a)))
~~~

**范围**　每个步骤都假定能从前一种做法学会后一种做法。第 250 页的两项等值说明该换成什么话，能实行这些步骤是第 264 页的主张。

## 从「雪是白的」造出名词和从 lion 造出名词

[第七章第 246、251–253、262、270 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=264>)

> That snow is white is a proposition

塞拉斯把「雪是白的是个命题」读成「和 Snow is white 同职的都是句子」。由普通名词构成的名词化项还有别的可能。说 the lion 可以分指一头头狮子，说 lionhood 又用到了「是狮子」所起的分类作用。

### 3920

例证　[`snowIsWhiteAsExample`](../../PhilosophyLean/Brandom.lean#L2478)

按塞拉斯对「雪是白的是个命题」的两步改说，先归到相应的分配式单称词，再说同「雪是白的」起同样作用的都是陈述句。若样本属于自己所示的一类且同职保有陈述句的资格，就可以由归类推出样本为陈述句，反过来也可推。

~~~text
∀(E : 𝒰) (role : E → E → Prop) (sentence, proposition, dstSentence : E → Prop) (snow : E) . (proposition(snow) ↔ dstSentence(snow)) ⟶ (dstSentence(snow) ↔ (∀(e : E) . role(e,snow) ⟶ sentence(e))) ⟶ role(snow,snow) ⟶ (∀(e : E) . role(e,snow) ⟶ sentence(snow) ⟶ sentence(e)) ⟶ (proposition(snow) ↔ sentence(snow))
~~~

**范围**　第 252 页写作句子，第 270 页明说陈述句。这项归类用的是样本的语法作用。

### 3921

推论　[`doubleUseOfLion`](../../PhilosophyLean/Brandom.lean#L2713)

「狮子」给出怎样数出一头头狮子的条件，据此可分指这些狮子。它又有应用条件，能用作「是狮子」来分类，由此还可以构成「狮性」一类的种名。

~~~text
∀(E : 𝒰) (individuates, applies, permitsDST, permitsKindName : E → Prop) (associatedPredicate : E → E) (lion : E) . individuates(lion) ⟶ applies(lion) ⟶ (∀(e : E) . individuates(e) ⟶ permitsDST(e)) ⟶ (∀(e : E) . applies(e) ⟶ applies(associatedPredicate(e))) ⟶ (∀(e : E) . applies(associatedPredicate(e)) ⟶ permitsKindName(e)) ⟶ permitsDST(lion) ∧ permitsKindName(lion) ∧ applies(associatedPredicate(lion))
~~~

**范围**　这里考察兼有这两种条件的普通名词。第 270 页重提应用条件在这里担负的作用，布兰顿对怎样由此避开共相仍有疑虑。

## 由同职关系再引进抽象项

[第七章第 239、242–244、264–268 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=280>)

> the equivalence relation that is the abstractor

第 242 页明说可以用同职关系作抽象的根据，同时强调点引号本身只形成普通名词。布兰顿在第 268 页注 45 又提这个办法，考虑一种容许名词化的词既给表达式分类、又有所指的解释。以下沿这一提示展开，区分已有的归类和另加的指称条件。

### 3922

概念与条件　[`referenceByAnAbstractor`](../../PhilosophyLean/Brandom.lean#L2490)

若给每项表达式配一个抽象项，规定抽象项相同恰好就是原表达式同职，再规定名词化所得的词恰指这个抽象项，那么原来的表达式同职，当且仅当名词化的两项有共同的所指。

~~~text
∀(E, N, O : 𝒰) (role : E → E → Prop) (nominal : E → N) (ref : N → O → Prop) (abstract : E → O) . (∀(e, f : E) . abstract(e) = abstract(f) ↔ role(e,f)) ⟶ (∀(e : E) (x : O) . ref(nominal(e),x) ↔ x = abstract(e)) ⟶ (∀(e, f : E) . role(e,f) ↔ (∃(x : O) . ref(nominal(e),x) ∧ ref(nominal(f),x)))
~~~

**范围**　第 268 页注 45 提供用等价关系作抽象根据的方向。两项关于所指的规定是这里加上的。

### 3923

推论　[`roleClassAbstraction`](../../PhilosophyLean/Brandom.lean#L2505)

用「同样本起一样的作用」划出一类表达式。若同职是等价关系，按成员相等就算同一类，两个这样构成的类相同，恰好就是两个样本同职。

~~~text
∀(E : 𝒰) (role : E → E → Prop) . (∀(e : E) . role(e,e)) ⟶ (∀(e, f : E) . role(e,f) ⟶ role(f,e)) ⟶ (∀(e, f, g : E) . role(e,f) ⟶ role(f,g) ⟶ role(e,g)) ⟶ (∃(classOf : E → E → Prop) . (∀(e, g : E) . classOf(e,g) ↔ role(g,e)) ∧ (∀(e, f : E) . classOf(e) = classOf(f) ↔ role(e,f)))
~~~

**范围**　第 242 页把等价类列为可以采用的读法之一。此处用谓词表示类，按外延判同。是否拿这一类作所指仍取决于解释。

### 3924

概念与条件　[`applyingAPredicateViaItsClass`](../../PhilosophyLean/Brandom.lean#L2523)

把「例示三角性」解释成同职一类中有个谓词适用于此物。这样解释能逐项保住它同「是三角形的」的等值，恰须同职项的适用性可以传给样本。

~~~text
∀(E, O : 𝒰) (role : E → E → Prop) (applies : E → O → Prop) . (∀(e : E) . role(e,e)) ⟶ ((∀(e, f : E) (x : O) . role(f,e) ⟶ applies(f,x) ⟶ applies(e,x)) ↔ (∀(e : E) (x : O) . applies(e,x) ↔ (∃(f : E) . role(f,e) ∧ applies(f,x))))
~~~

**范围**　第 264 页肯定两种说法等值。这里从第 242 页的备选解释出发，查清按这一路解释等值需要的条件。

### 3925

例证　[`classifyingWithAnAdditionalReferent`](../../PhilosophyLean/Brandom.lean#L2536)

若同职是等价关系，同 triangular 同职的都是形容词，就能拿同职的类给相应名词化项配所指。按这个配法，「三角性」所配的一类包括样本本身，其中都是形容词，两项所配的是同一类也正好以同职为准。

~~~text
∀(E : 𝒰) (role : E → E → Prop) (adjective : E → Prop) (triangular : E) . (∀(e : E) . role(e,e)) ⟶ (∀(e, f : E) . role(e,f) ⟶ role(f,e)) ⟶ (∀(e, f, g : E) . role(e,f) ⟶ role(f,g) ⟶ role(e,g)) ⟶ (∀(e : E) . role(e,triangular) ⟶ adjective(e)) ⟶ (∃(ref : E → E → Prop) . (∀(e, f : E) . ref(e) = ref(f) ↔ role(e,f)) ∧ ref(triangular,triangular) ∧ (∀(e : E) . ref(triangular,e) ⟶ adjective(e)))
~~~

**范围**　这里顺着布兰顿所说的容许性读法，给出可以和归类并存的一种指称解释。性质究竟是不是表达式的类，原文没有作此认定。

### 3926

例证　[`germanExampleAndAbstraction`](../../PhilosophyLean/Brandom.lean#L2548)

若 triangular 与 dreieckig 同职，按同职判抽象项相同，并将名词化所得的词解释为指这个项，那么同英语样本同职的都是形容词，就有同德语样本同职的也都是形容词，两个抽象名词还指到同一项。

~~~text
∀(E, N, O : 𝒰) (role : E → E → Prop) (nominal : E → N) (ref : N → O → Prop) (abstract : E → O) (adjective : E → Prop) (triangular, dreieckig : E) . (∀(e, f : E) . abstract(e) = abstract(f) ↔ role(e,f)) ⟶ (∀(e : E) (x : O) . ref(nominal(e),x) ↔ x = abstract(e)) ⟶ role(triangular,dreieckig) ⟶ (∀(e : E) . role(e,triangular) ⟶ adjective(e)) ⟶ (∀(e : E) . role(e,dreieckig) ⟶ adjective(e)) ∧ (∃(x : O) . ref(nominal(triangular),x) ∧ ref(nominal(dreieckig),x))
~~~

**范围**　第 239 至 244 页的翻译用例只需前一项归类。后一项同指用到了第 268 页注 45 所提示的补充解释。

## 设想从未有过语言

[第五章第 196–197 页，参看第七章第 243–245、250、269 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=256>)

> expression-types in merely possible languages

第 244 页括号里说，连语言都未曾有过时，要容许点引号形成的普通名词也适用于仅仅可能的语言中的表达式类型。第 269 页把这个办法同塞拉斯讲的「狭义的世界」对读。先分清可用来归类的型、现实用过的型和一次使用。

### 3908

推论　[`virtualTypesWithoutSpeakers`](../../PhilosophyLean/Brandom.lean#L2298)

设从来没有说话者，而现实语言总得有人使用。若有一种可能的语言含有与 triangular 同职的表达式，这些同职项又都算形容词，就能指出这样一个形容词的型，虽属某种可能语言，却不属于那一世界的任何现实语言。

~~~text
∀(L, E : 𝒰) (possible, actual, hasUsers : L → Prop) (belongs : E → L → Prop) (asTriangular, adjective : E → Prop) . (∀(l : L) . actual(l) ⟶ hasUsers(l)) ⟶ (∀(l : L) . ¬hasUsers(l)) ⟶ (∃(l : L) (e : E) . possible(l) ∧ belongs(e,l) ∧ asTriangular(e)) ⟶ (∀(l : L) (e : E) . possible(l) ⟶ belongs(e,l) ⟶ asTriangular(e) ⟶ adjective(e)) ⟶ (∃(e : E) . asTriangular(e) ∧ adjective(e) ∧ (∃(l : L) . possible(l) ∧ belongs(e,l)) ∧ ¬(∃(l : L) . actual(l) ∧ belongs(e,l)))
~~~

**范围**　第 244 页容纳虚拟的型。这里把有合适的可能语言当作条件，借它才取得一个样本。

### 3928

概念与条件　[`typesAndTheirTokens`](../../PhilosophyLean/Brandom.lean#L2726)

现实中一次说出的话给出它所属的型和语言。既然现实语言也可能，这个型总归属于某种可能语言。若一个型只属于没有实现的语言，就不能指望在当地找出一次实际说话来作它的样本。

~~~text
∀(T, E, L : 𝒰) (typeOf : T → E) (languageOf : T → L) (belongs : E → L → Prop) (actual, possible : L → Prop) (uttered : T → Prop) . (∀(t : T) . uttered(t) ⟶ actual(languageOf(t)) ∧ belongs(typeOf(t),languageOf(t))) ⟶ (∀(l : L) . actual(l) ⟶ possible(l)) ⟶ (∀(t : T) . uttered(t) ⟶ (∃(l : L) . possible(l) ∧ belongs(typeOf(t),l))) ∧ (∀(e : E) . (∀(l : L) . belongs(e,l) ⟶ ¬actual(l)) ⟶ ¬(∃(t : T) . uttered(t) ∧ typeOf(t) = e))
~~~

**范围**　这里分别量化一次说话、表达式的型和语言。第 243 页用语词举例，第 244 页把所举一类的范围扩展到虚拟的型。

### 3927

概念与条件　[`beforeSpeechAndNeverSpeaking`](../../PhilosophyLean/Brandom.lean#L2312)

在我们的历史里，说话者一度还没有出现，如今已有。在从来没有说话者的另一段历史里，同一早期也没有说话者。两段历史有这一点相同，后一段的全时判断却用不到前一段上。

~~~text
∀(W, T : 𝒰) (discursive : W → T → Prop) (ours, silent : W) (early, now : T) . ¬discursive(ours,early) ⟶ discursive(ours,now) ⟶ (∀(t : T) . ¬discursive(silent,t)) ⟶ ¬discursive(silent,early) ∧ ours ≠ silent ∧ ¬(∀(w : W) . ¬discursive(w,early) ⟶ (∀(t : T) . ¬discursive(w,t)))
~~~

**范围**　第 269 页并举两种情形。第五章第 197 页的光子例用的是我们这段历史中的早期。

### 3943

推论　[`anUninstantiatedType`](../../PhilosophyLean/Brandom.lean#L2695)

若有同 triangular 同职的虚拟类型，而且把这种类型收入狭义世界，即使没有任何现实语词，也已有一种属于这世界的型。它在当地没有一次实例，于是不能要求这里每一种型都在当地用过。

~~~text
∀(E, T : 𝒰) (virtual, narrow, asTriangular : E → Prop) (token : T → E → Prop) . (∃(e : E) . virtual(e) ∧ asTriangular(e)) ⟶ (∀(e : E) . virtual(e) ⟶ asTriangular(e) ⟶ narrow(e)) ⟶ (∀(t : T) (e : E) . ¬token(t,e)) ⟶ (∃(e : E) . asTriangular(e) ∧ narrow(e) ∧ ¬(∃(t : T) . token(t,e))) ∧ ¬(∀(e : E) . narrow(e) ⟶ (∃(t : T) . token(t,e)))
~~~

**范围**　把这类虚拟的型收入狭义世界是这一步另加的条件。第 269 页恰在考虑怎样说明这个条件。

## 狭义的世界和点引号所分的一类

[第七章第 245–247、249–251、269 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=281>)

> the nondiscursive world

布兰顿引《命名与言说》说，例示和共相只在广义上属于世界，这个意义把参与者所见的语言规范与作用也包括在内。若狭义的世界指没有言说者的世界，给可能的语言留出位置以后，还有一层要说明。布兰顿推测塞拉斯会把点引号所分的「多中之一」同共相区别开来。

### 3932

推论　[`classifiedNotExemplified`](../../PhilosophyLean/Brandom.lean#L2780)

若把这「多中之一」收入狭义世界，又排除共相，例示所及限于共相，它就不能是共相。归它管的表达式可以由它分类，却不以例示方式与它相联。

~~~text
∀(K, E : 𝒰) (narrow, universal : K → Prop) (classifies, exemplified : K → E → Prop) (k : K) . narrow(k) ⟶ (∀(u : K) . universal(u) ⟶ ¬narrow(u)) ⟶ (∀(u : K) (e : E) . exemplified(u,e) ⟶ universal(u)) ⟶ (∃(e : E) . classifies(k,e)) ⟶ ¬universal(k) ∧ (∃(e : E) . classifies(k,e) ∧ ¬exemplified(k,e))
~~~

**范围**　第 269 页布兰顿用推测语气替塞拉斯考虑这项答复。是否把这种「多中之一」收入狭义世界，正是需要说明的前提。

## 随译文一起更换样本

[第七章第 239、242–244、262、269 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=256>)

> they can be translated into other languages

德语中说「三角性是一种性质」，用普通引号提及英语词 triangular，和改用德语词 dreieckig 举例，得到的是两种不同的说法。第 244 页让点引号里的样本也随整句翻译。第 269 页则把设想再推进到从没有任何说话者的情形。

### 3941

推论　[`usingTheGermanIllustration`](../../PhilosophyLean/Brandom.lean#L2647) · [C48](../../READINGS.md#c48)

若同职是等价关系，德语与英语样本同职，以德语样本示范的一类都是形容词，换英语样本作同样的归类也成立。若当地用德语词而未用英语词，德语词本身就是一个不同于英语词的在用实例。

~~~text
∀(E : 𝒰) (role : E → E → Prop) (used, adjective : E → Prop) (triangular, dreieckig : E) . (∀(e : E) . role(e,e)) ⟶ (∀(e, f : E) . role(e,f) ⟶ role(f,e)) ⟶ (∀(e, f, g : E) . role(e,f) ⟶ role(f,g) ⟶ role(e,g)) ⟶ role(triangular,dreieckig) ⟶ ¬used(triangular) ⟶ used(dreieckig) ⟶ (∀(e : E) . role(e,dreieckig) ⟶ adjective(e)) ⟶ (∀(e : E) . role(e,triangular) ⟶ adjective(e)) ∧ (∃(e : E) . used(e) ∧ role(e,triangular) ∧ e ≠ triangular ∧ adjective(e))
~~~

**范围**　第 239 页的困难在于提到哪一种语言里的哪个词。第 244 页让样本随译文更换，实际用例由这里的德语条件提供。

### 3929

推论　[`aVirtualRoleInTranslation`](../../PhilosophyLean/Brandom.lean#L2743)

两个样本同职，用任一个来划分可能语言中的表达式类型，得到的仍是同一类。某个型若在一种可能语言中符合头一个样本，就可以用原来那种语言、原来那个型来满足换过的归类。

~~~text
∀(E, L : 𝒰) (possible : L → Prop) (belongs : E → L → Prop) (role : E → E → Prop) (a, b : E) . (∀(e : E) . role(e,e)) ⟶ (∀(e, f : E) . role(e,f) ⟶ role(f,e)) ⟶ (∀(e, f, g : E) . role(e,f) ⟶ role(f,g) ⟶ role(e,g)) ⟶ role(a,b) ⟶ (∀(e : E) . (∃(l : L) . possible(l) ∧ belongs(e,l) ∧ role(e,a)) ↔ (∃(l : L) . possible(l) ∧ belongs(e,l) ∧ role(e,b)))
~~~

**范围**　这里把第 244 页连续两步接起来。更换样本时，所考虑的可能语言范围不变。

## 从未有过说话者时的三角性

[第七章第 244、249–250、269 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=281>)

> Triangularity is a property

即使没有任何说话者，「三角性是一种性质」仍为真。布兰顿追问，若按塞拉斯的办法换成对同职项的归类，怎样既保住这句话，又交代这些项属于哪种意义上的世界。第 244 页的可能语言在这里关系到能否给出一个同职项。

### 3901

推论　[`predicationWithoutSpeech`](../../PhilosophyLean/Brandom.lean#L2677) · [C50](../../READINGS.md#c50)

即使从未有过说话者，「三角性是一种性质」仍然为真。若照塞拉斯的释义，「•triangular• 这一类是谓词」也要为真。若再有一种可能语言提供同职的型，又把这样的型收入狭义世界，就可在狭义世界里找到一个同职的谓词。

~~~text
∀(W, L, E : 𝒰) (silent, propertyClaim, predicateClaim : W → Prop) (possible : W → L → Prop) (belongs : E → L → Prop) (asTriangular, predicate : E → Prop) (narrow : W → E → Prop) . (∀(w : W) . silent(w) ⟶ propertyClaim(w)) ⟶ (∀(w : W) . propertyClaim(w) ⟶ predicateClaim(w)) ⟶ (∀(w : W) . predicateClaim(w) ⟶ (∀(l : L) (e : E) . possible(w,l) ⟶ belongs(e,l) ⟶ asTriangular(e) ⟶ predicate(e))) ⟶ (∀(w : W) . silent(w) ⟶ predicateClaim(w) ∧ ((∃(l : L) (e : E) . possible(w,l) ∧ belongs(e,l) ∧ asTriangular(e)) ⟶ (∀(e : E) . (∃(l : L) . possible(w,l) ∧ belongs(e,l)) ⟶ asTriangular(e) ⟶ narrow(w,e)) ⟶ (∃(e : E) . narrow(w,e) ∧ asTriangular(e) ∧ predicate(e))))
~~~

**范围**　第 269 页布兰顿把前一项承诺归给塞拉斯，又指出后一项存在要求还需说明。这里把可能的实例和把有关的型算入狭义世界分别写成条件。

### 3942

概念与条件　[`narrowStandingOfVirtualTypes`](../../PhilosophyLean/Brandom.lean#L2661) · [C49](../../READINGS.md#c49)

若一种可能语言中确有同职项，且这些项都算谓词，那么再把这些型收入狭义世界，那里就有这样一个谓词。若狭义世界里没有同职项，便有一个属于可能语言却不在狭义世界之内的同职谓词。

~~~text
∀(E, L : 𝒰) (possible : L → Prop) (belongs : E → L → Prop) (asTriangular, predicate, narrow : E → Prop) . (∃(l : L) (e : E) . possible(l) ∧ belongs(e,l) ∧ asTriangular(e)) ⟶ (∀(l : L) (e : E) . possible(l) ⟶ belongs(e,l) ⟶ asTriangular(e) ⟶ predicate(e)) ⟶ ((∀(e : E) . (∃(l : L) . possible(l) ∧ belongs(e,l)) ⟶ asTriangular(e) ⟶ narrow(e)) ⟶ (∃(e : E) . narrow(e) ∧ asTriangular(e) ∧ predicate(e))) ∧ (¬(∃(e : E) . narrow(e) ∧ asTriangular(e)) ⟶ (∃(l : L) (e : E) . possible(l) ∧ belongs(e,l) ∧ asTriangular(e) ∧ predicate(e) ∧ ¬narrow(e)))
~~~

**范围**　第 269 页没有解决怎样说明狭义世界。这里写明由所谈的型到那个世界里的存在还用到了哪一步。

## 真正的单称词与指称的成败

[第七章第 265–268 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=279>)

> Genuine singular terms in this sense can fail to refer

布兰顿把塞拉斯对名词化的限制分成语用和语义两层。语用的一层指出说话时在给表达式分类。语义的一层主张，某些名词化的单称词只在表面上像指称的词。即使接受这种划分，一个真正的单称词也可能未能指到东西。

### 3930

概念与条件　[`failedAndExcludedReference`](../../PhilosophyLean/Brandom.lean#L2754)

一个真正的单称词在这里没有指到任何东西。若它在某种可能的使用中能指到一物，那次使用必同这次有别。这次失败也已足见真正的单称词未必在这里都有所指。

~~~text
∀(N, O, S : 𝒰) (genuine : N → Prop) (ref : S → N → O → Prop) (name : N) (here : S) . genuine(name) ⟶ (∀(x : O) . ¬ref(here,name,x)) ⟶ (∃(s : S) (x : O) . ref(s,name,x)) ⟶ (∃(s : S) (x : O) . s ≠ here ∧ ref(s,name,x)) ∧ ¬(∀(n : N) . genuine(n) ⟶ (∃(x : O) . ref(here,n,x)))
~~~

**范围**　第 267 页说这类词也有指称失败的情形。这里另取其中有可能指称成功的情形来说明。

### 3931

推论　[`functionalClassificationAndExclusion`](../../PhilosophyLean/Brandom.lean#L2764)

若指称算归类以外的另一种作用，再取「归类穷尽这类名词化项的作用」这一限制，就可排除这种指称。若其中有一项确有所指，便有一项虽作归类却还有别的作用。

~~~text
∀(N, O : 𝒰) (nominalized, classifies, exhaustedByClassification : N → Prop) (ref : N → O → Prop) . (∀(n : N) . nominalized(n) ⟶ classifies(n)) ⟶ (∀(n : N) (x : O) . classifies(n) ⟶ ref(n,x) ⟶ ¬exhaustedByClassification(n)) ⟶ ((∀(n : N) . nominalized(n) ⟶ exhaustedByClassification(n)) ⟶ (∀(n : N) (x : O) . nominalized(n) ⟶ ¬ref(n,x))) ∧ ((∃(n : N) (x : O) . nominalized(n) ∧ ref(n,x)) ⟶ (∃(n : N) . classifies(n) ∧ ¬exhaustedByClassification(n)))
~~~

**范围**　第 268 页区别排斥性和容许性的读法，说明主张任何一种都须提出理由。这里列出按前一种走时用到的补充判断。

## 由语义唯名论到本体论唯名论

[第七章第 267–272 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=282>)

> the real to what is nameable

在布兰顿的重构中，语义主张划分真正和表面的单称词，本体论主张把实在限在真正的单称词所能指的范围。科塔宾斯基把两项联系明说出来。布兰顿认为塞拉斯也有此意，末页却指出，先一项主张本身给不出后一项。

### 3939

概念与条件　[`semanticRestrictionAndReality`](../../PhilosophyLean/Brandom.lean#L200)

假定跨范畴名词化得来的词都不是真正的单称词。这样一来，说每一实在者都能由真正的单称词指到，就等于说每一实在者都能由这一类以外的真正单称词指到。

~~~text
∀(N, O, S : 𝒰) (crossCategory, genuine : N → Prop) (ref : S → N → O → Prop) (real : O → Prop) . (∀(n : N) . crossCategory(n) ⟶ ¬genuine(n)) ⟶ ((∀(x : O) . real(x) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ref(s,n,x))) ↔ (∀(x : O) . real(x) ⟶ (∃(s : S) (n : N) . ¬crossCategory(n) ∧ genuine(n) ∧ ref(s,n,x))))
~~~

**范围**　第 272 页指出后一项存在要求还得另立。两边都说可能有这种使用，未要求眼下已有名字。

### 3940

推论　[`genuineNamesForProcesses`](../../PhilosophyLean/Brandom.lean#L217)

若承认确有实在的过程，实在者又一概可用真正的单称词指到，便须说明怎样指称这些过程。把跨范畴的名词化项排除在真名以外，连动词所成的这类名词也在其内，就得能给这些过程另找真名。

~~~text
∀(N, O, S : 𝒰) (fromVerb, crossCategory, genuine : N → Prop) (ref : S → N → O → Prop) (real, process : O → Prop) . (∀(n : N) . fromVerb(n) ⟶ crossCategory(n)) ⟶ (∀(n : N) . crossCategory(n) ⟶ ¬genuine(n)) ⟶ (∀(x : O) . real(x) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ref(s,n,x))) ⟶ (∃(x : O) . real(x) ∧ process(x)) ⟶ (∃(x : O) (s : S) (n : N) . real(x) ∧ process(x) ∧ genuine(n) ∧ ¬fromVerb(n) ∧ ref(s,n,x)) ∧ (∀(x : O) . real(x) ⟶ process(x) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ¬crossCategory(n) ∧ ref(s,n,x)))
~~~

**范围**　第 271 页布兰顿想到塞拉斯晚期的过程，动名词或现在分词本来很适合指称它们。这里同时取了可命名性要求和语义限制，未替塞拉斯断定要怎么处理这类词。

### 3933

推论　[`apparentNamesAndRealSubjects`](../../PhilosophyLean/Brandom.lean#L2563)

若真正和表面的单称词互斥，实在的东西又一概可用真正的单称词指到，就没有一件实在的东西，凡可能指到它的词都只是表面的单称词。

~~~text
∀(N, O, S : 𝒰) (ostensible, genuine : N → Prop) (ref : S → N → O → Prop) (real : O → Prop) . (∀(n : N) . ostensible(n) ⟶ ¬genuine(n)) ⟶ (∀(x : O) . real(x) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ref(s,n,x))) ⟶ ¬(∃(x : O) . real(x) ∧ (∀(s : S) (n : N) . ref(s,n,x) ⟶ ostensible(n)))
~~~

**范围**　第 269 至 270 页把排除共相同这种可命名性要求相联。这里按各种可能的指称方式考察同一对象。

### 3934

推论　[`whenExcludingNamesExcludesObjects`](../../PhilosophyLean/Brandom.lean#L2576)

若所谈一类事物中的实在者都可用真名指到，而可能指到这类对象的真名又只会出自跨范畴的名词化，那么一旦把这些词排除在真名之外，这一类里就不能有实在者。

~~~text
∀(N, O, S : 𝒰) (crossCategory, genuine : N → Prop) (ref : S → N → O → Prop) (real, subject : O → Prop) . (∀(n : N) . crossCategory(n) ⟶ ¬genuine(n)) ⟶ (∀(x : O) . real(x) ⟶ subject(x) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ref(s,n,x))) ⟶ (∀(x : O) (s : S) (n : N) . subject(x) ⟶ genuine(n) ⟶ ref(s,n,x) ⟶ crossCategory(n)) ⟶ ¬(∃(x : O) . subject(x) ∧ real(x))
~~~

**范围**　这里另须排除由其他真名指到这些对象的可能。这也是第 272 页分开语义与本体论主张时要留意的条件。

## 一次游泳和一次加热

[第七章第 245–247、267–271 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=283>)

> particular swimmings and heatings

布兰顿自述，塞拉斯没有谈到动名词这一例。swimming 从动词而来，却像 dog 一样可以用来分出一个个事例。若塞拉斯晚期谈的过程是延续的事件，把所有动词名词化所得的词都排除在真正的单称词之外，就可能错过这些用法。

### 3935

例证　[`swimmingAsAParticular`](../../PhilosophyLean/Brandom.lean#L2591)

按布兰顿的类比，一次游泳归入「游泳」这个普通名词，正如一条狗归入「狗」。若这里依分指的读法区分归类和例示，两例都可用普通名词来分出个别者，关系也就都不作例示解。

~~~text
∀(O, K : 𝒰) (fallsUnder, exemplifies : O → K → Prop) (sortal : K → Prop) (swim, dog : O) (swimming, dogKind : K) . fallsUnder(swim,swimming) ⟶ fallsUnder(dog,dogKind) ⟶ sortal(swimming) ⟶ sortal(dogKind) ⟶ (∀(x : O) (k : K) . sortal(k) ⟶ fallsUnder(x,k) ⟶ ¬exemplifies(x,k)) ⟶ ¬exemplifies(swim,swimming) ∧ ¬exemplifies(dog,dogKind) ∧ (∃(k : K) . sortal(k) ∧ fallsUnder(swim,k) ∧ ¬exemplifies(swim,k))
~~~

**范围**　公式第二项指按分指方式理解的「多中之一」。第 271 页是布兰顿用这个例子反查自己对塞拉斯的概括。

### 3936

推论　[`aGerundNamingAnEvent`](../../PhilosophyLean/Brandom.lean#L2793)

动名词是跨范畴名词化的一种。若真能用动名词指称这一次游泳，便得放宽「凡跨范畴名词化项均非真名」的限制。若维持这条限制，又准许这一次游泳能有真名，就须有别的指称方式。

~~~text
∀(N, O, S : 𝒰) (gerund, crossCategory, genuine : N → Prop) (ref : S → N → O → Prop) (swim : O) . (∀(n : N) . gerund(n) ⟶ crossCategory(n)) ⟶ ((∃(s : S) (n : N) . gerund(n) ∧ genuine(n) ∧ ref(s,n,swim)) ⟶ ¬(∀(n : N) . crossCategory(n) ⟶ ¬genuine(n))) ∧ ((∀(n : N) . crossCategory(n) ⟶ ¬genuine(n)) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ref(s,n,swim)) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ¬gerund(n) ∧ ref(s,n,swim)))
~~~

**范围**　第 271 页布兰顿考虑过自己是否把限制说得太宽。后一推论特意保留这一次游泳确实能有真名的条件。

## 科学作尺度和实在者都可用真名指称

[第一章第 30–32 页，参看第七章第 269–272 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=284>)

> The descriptive language of science

末页再次引出「在描述和解释世界这一方面，科学是万物的尺度」。即使限于能描述的东西，科学的描述语言仍可有不同的语义解释。布兰顿由此说明，把实在限于真正单称词所能指的个别者，在塞拉斯那里另有其地位。

### 3937

概念与条件　[`interpretingScientificDescriptions`](../../PhilosophyLean/Brandom.lean#L2604)

要对所取的任一实在范围都能从「其中的东西科学可以描述」走到「其中的东西都有真名可指」，恰须科学所能描述的每个对象都能用真名指到。

~~~text
∀(D, N, O, S : 𝒰) (describes : D → O → Prop) (scientific : D → Prop) (genuine : N → Prop) (ref : S → N → O → Prop) . ((∀(real : O → Prop) . (∀(x : O) . real(x) ⟶ (∃(d : D) . scientific(d) ∧ describes(d,x))) ⟶ (∀(x : O) . real(x) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ref(s,n,x)))) ↔ (∀(d : D) (x : O) . scientific(d) ⟶ describes(d,x) ⟶ (∃(s : S) (n : N) . genuine(n) ∧ ref(s,n,x))))
~~~

**范围**　反向核查时，可以只取一项科学描述所及的那个对象。这里考察普遍可行的推论，因而对所取范围量化。

### 3938

概念与条件　[`scienceUnderDifferentInterpretations`](../../PhilosophyLean/Brandom.lean#L2623)

即使每种解释都让科学能描述一切实在者，也都排除了跨范畴名词化项作真名，要让实在者在各种解释下都可命名，仍须在每种解释下为科学所描述的每一实在者找到一个这类名词化项以外的真名。找得到也就够了。

~~~text
∀(I, D, N, O, S : 𝒰) (scientific : D → Prop) (describes : I → D → O → Prop) (genuine : I → N → Prop) (crossCategory : N → Prop) (ref : I → S → N → O → Prop) (real : O → Prop) . (∀(i : I) (x : O) . real(x) ⟶ (∃(d : D) . scientific(d) ∧ describes(i,d,x))) ⟶ (∀(i : I) (n : N) . crossCategory(n) ⟶ ¬genuine(i,n)) ⟶ ((∀(i : I) (x : O) . real(x) ⟶ (∃(s : S) (n : N) . genuine(i,n) ∧ ref(i,s,n,x))) ↔ (∀(i : I) (d : D) (x : O) . scientific(d) ⟶ describes(i,d,x) ⟶ real(x) ⟶ (∃(s : S) (n : N) . ¬crossCategory(n) ∧ genuine(i,n) ∧ ref(i,s,n,x))))
~~~

**范围**　第 272 页提醒，科学的描述语言本身也容有不同解释。这里甚至一概接受语义上的排除。容许解释不同，能用来作描述的词、可采用的真名都可以跟着变。
