# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　PhG

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/PhG.lean)

## S1

`Recheck.PhG.announcingPurposeAndResult`　[Lean 声明与证明](../checks/PhG.lean#L9) · [原条 0741](../entries/04-PhG.md#0741)

若只宣布目的还没有展开事情本身，而要呈现整体就得在它的生成中说出结果，那么既宣布目的又只报出结果，仍只是认识的开头。

**范围**　序言第 3 段容许用目的和结果交代开头。这里把「只报出」具体落实为没有展示这个结果的生成。

~~~text
∀ {P R G : Type} (states : P → R → Prop) (presents : P → G → Prop) (becomes : G → R → Prop) (whole : P → R → Prop) (announces begins : P → Prop), (∀ (p : P) (r : R), whole p r ↔ states p r ∧ ∃ (g : G), becomes g r ∧ presents p g) → (∀ (p : P) (r : R), announces p → states p r → begins p) → ∀ {p : P} {r : R}, announces p → states p r → (∀ (g : G), becomes g r → ¬presents p g) → begins p ∧ ¬whole p r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P R G : Type} (states : P → R → Prop) (presents : P → G → Prop) (becomes : G → R → Prop) (whole : P → R → Prop) (announces begins : P → Prop), (∀ (p : P) (r : R), Iff (whole p r) (And (states p r) (@Exists G fun (g : G) => And (becomes g r) (presents p g)))) → (∀ (p : P) (r : R), announces p → states p r → begins p) → ∀ {p : P} {r : R}, announces p → states p r → (∀ (g : G), becomes g r → Not (presents p g)) → And (begins p) (Not (whole p r))
~~~

</details>

## S2

`Recheck.PhG.theLifeOfTheWhole`　[Lean 声明与证明](../checks/PhG.lean#L21) · [原条 0742](../entries/04-PhG.md#0742)

若花蕾、花和果实因过渡而成为有机统一的必要环节，而这三者的同等必要性构成这株植物的生命，那么在花排挤花蕾、果实排挤花的地方，也正有这种生命的统一。

**范围**　序言第 2 段末由同等必要性说到整体的生命。末项前提限于原段列举的三种形态。

~~~text
∀ {F : Type} (displaces incompatible passesInto : F → F → Prop) (moment necessary : F → Prop) (bud blossom fruit : F) (life : F → F → F → Prop), displaces blossom bud → displaces fruit blossom → passesInto bud blossom → passesInto blossom fruit → (∀ (x y : F), displaces y x → incompatible x y) → (∀ (x y : F), passesInto x y → moment x ∧ moment y) → (∀ (x : F), moment x → necessary x) → (necessary bud → necessary blossom → necessary fruit → life bud blossom fruit) → incompatible bud blossom ∧ incompatible blossom fruit ∧ life bud blossom fruit
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {F : Type} (displaces incompatible passesInto : F → F → Prop) (moment necessary : F → Prop) (bud blossom fruit : F) (life : F → F → F → Prop), displaces blossom bud → displaces fruit blossom → passesInto bud blossom → passesInto blossom fruit → (∀ (x y : F), displaces y x → incompatible x y) → (∀ (x y : F), passesInto x y → And (moment x) (moment y)) → (∀ (x : F), moment x → necessary x) → (necessary bud → necessary blossom → necessary fruit → life bud blossom fruit) → And (incompatible bud blossom) (And (incompatible blossom fruit) (life bud blossom fruit))
~~~

</details>

## S3

`Recheck.PhG.theAdvanceInAnObjection`　[Lean 声明与证明](../checks/PhG.lean#L36) · [原条 0742](../entries/04-PhG.md#0742)

对一种体系的反驳，若确从它的原则本身指出缺陷，又从这一步看到原则怎样得到补充，那么这同一次反驳中能认出否定活动和积极进展。

**范围**　把序言第 2 段末「反对一个哲学体系」接到第 24 段关于彻底反驳的论述来读。这里考察反驳自身的进展，没有预先把每一套体系定为必要环节。

~~~text
∀ {P M : Type} (principleOnly deficient : P → Prop) (thoroughRefutation showsDefect fromWithin develops suppliesWhatLacks negative positive : M → P → Prop), (∀ (p : P), principleOnly p → deficient p) → (∀ (m : M) (p : P), thoroughRefutation m p → showsDefect m p ∧ fromWithin m p) → (∀ (m : M) (p : P), showsDefect m p → fromWithin m p → develops m p) → (∀ (m : M) (p : P), develops m p → deficient p → suppliesWhatLacks m p) → (∀ (m : M) (p : P), showsDefect m p → negative m p) → (∀ (m : M) (p : P), develops m p → suppliesWhatLacks m p → positive m p) → ∀ {m : M} {p : P}, principleOnly p → thoroughRefutation m p → negative m p ∧ positive m p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P M : Type} (principleOnly deficient : P → Prop) (thoroughRefutation showsDefect fromWithin develops suppliesWhatLacks negative positive : M → P → Prop), (∀ (p : P), principleOnly p → deficient p) → (∀ (m : M) (p : P), thoroughRefutation m p → And (showsDefect m p) (fromWithin m p)) → (∀ (m : M) (p : P), showsDefect m p → fromWithin m p → develops m p) → (∀ (m : M) (p : P), develops m p → deficient p → suppliesWhatLacks m p) → (∀ (m : M) (p : P), showsDefect m p → negative m p) → (∀ (m : M) (p : P), develops m p → suppliesWhatLacks m p → positive m p) → ∀ {m : M} {p : P}, principleOnly p → thoroughRefutation m p → And (negative m p) (positive m p)
~~~

</details>

## S4

`Recheck.PhG.theFitnessSeenAfterwards`　[Lean 声明与证明](../checks/PhG.lean#L54) · [原条 0762](../entries/04-PhG.md#0762)

若作图的用处要在证明中回头才看得出，定理的概念又没有给出须这样作图的理由，那么作图虽能达到证明目的，所见的合目的性仍是外在的。

**范围**　序言第 44 段特意说「事后」。末项前提按这一段把只在事后显出的合目的性叫作外在的合目的性。

~~~text
∀ {T C F : Type} (usedFor splits restoredAtEnd followsFromConcept aptInProof : C → T → Prop) (otherFigure : F → T → Prop) (assignsPiecesTo : C → F → Prop) (seenAfterwards externallyPurposive : C → T → Prop), (∀ (c : C) (t : T), usedFor c t → splits c t ∧ restoredAtEnd c t) → (∀ (c : C) (t : T), splits c t → ∃ (f : F), otherFigure f t ∧ assignsPiecesTo c f) → (∀ (c : C) (t : T), usedFor c t → ¬followsFromConcept c t ∧ aptInProof c t) → (∀ (c : C) (t : T), usedFor c t → aptInProof c t → seenAfterwards c t) → (∀ (c : C) (t : T), ¬followsFromConcept c t → seenAfterwards c t → externallyPurposive c t) → ∀ {c : C} {t : T}, usedFor c t → (∃ (f : F), otherFigure f t ∧ assignsPiecesTo c f) ∧ restoredAtEnd c t ∧ aptInProof c t ∧ externallyPurposive c t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T C F : Type} (usedFor splits restoredAtEnd followsFromConcept aptInProof : C → T → Prop) (otherFigure : F → T → Prop) (assignsPiecesTo : C → F → Prop) (seenAfterwards externallyPurposive : C → T → Prop), (∀ (c : C) (t : T), usedFor c t → And (splits c t) (restoredAtEnd c t)) → (∀ (c : C) (t : T), splits c t → @Exists F fun (f : F) => And (otherFigure f t) (assignsPiecesTo c f)) → (∀ (c : C) (t : T), usedFor c t → And (Not (followsFromConcept c t)) (aptInProof c t)) → (∀ (c : C) (t : T), usedFor c t → aptInProof c t → seenAfterwards c t) → (∀ (c : C) (t : T), Not (followsFromConcept c t) → seenAfterwards c t → externallyPurposive c t) → ∀ {c : C} {t : T}, usedFor c t → And (@Exists F fun (f : F) => And (otherFigure f t) (assignsPiecesTo c f)) (And (restoredAtEnd c t) (And (aptInProof c t) (externallyPurposive c t)))
~~~

</details>

## S5

`Recheck.PhG.theSecondWorldAsRepresented`　[Lean 声明与证明](../checks/PhG.lean#L72) · [原条 0801](../entries/04-PhG.md#0801)

若把相反的规定重新分给各自独立的两个世界，其中一边又成为知觉的世界，另一边也依感性世界的样子被表象出来，知性便退回到先前的位置。

**范围**　第 159 段先陈述这种表面读法的后果，才在同一磁体上指出它的两极。这里的感性表象只说设想内在世界的方式。

~~~text
∀ {W : Type} (separate : W → W → Prop) (perceived imaginedAsSensible shownToSense : W → Prop) (returnsToPerception : W → W → Prop), (∀ (a b : W), separate a b → perceived a) → (∀ (a b : W), separate a b → imaginedAsSensible b ∧ ¬shownToSense b) → (∀ (a b : W), perceived a → imaginedAsSensible b → returnsToPerception a b) → ∀ {a b : W}, separate a b → perceived a ∧ imaginedAsSensible b ∧ ¬shownToSense b ∧ returnsToPerception a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (separate : W → W → Prop) (perceived imaginedAsSensible shownToSense : W → Prop) (returnsToPerception : W → W → Prop), (∀ (a b : W), separate a b → perceived a) → (∀ (a b : W), separate a b → And (imaginedAsSensible b) (Not (shownToSense b))) → (∀ (a b : W), perceived a → imaginedAsSensible b → returnsToPerception a b) → ∀ {a b : W}, separate a b → And (perceived a) (And (imaginedAsSensible b) (And (Not (shownToSense b)) (returnsToPerception a b)))
~~~

</details>

## S6

`Recheck.PhG.reflectedUnity`　[Lean 声明与证明](../checks/PhG.lean#L88) · [原条 0809](../entries/04-PhG.md#0809)

若生命在维持个体时消解其赖以自立的对立，又在分化中形成个体，而返回的统一把经历了消解的形态保存为已扬弃的环节，最初直接的统一还没有这种保存，那么两种统一的规定有别。

**范围**　第 172 段称返回的统一为反思的统一。区别在于它把经历过的环节保存在自身中。这里的相异指两个阶段，黑格尔把经历这些阶段的生命写作同一个整体。

~~~text
∀ {P F U : Type} (maintains consumesOther dissolves takesShape : P → F → Prop) (divides : P → Prop) (p : P) (initial result : U) (asSublated : U → F → Prop), (∃ (f : F), maintains p f) → (∀ (f : F), maintains p f → consumesOther p f) → (∀ (f : F), consumesOther p f → dissolves p f) → (∀ (f : F), dissolves p f → divides p) → (∀ (q : P), divides q → ∃ (g : F), takesShape q g) → (∀ (f g : F), maintains p f → dissolves p f → takesShape p g → asSublated result f) → (∀ (f : F), ¬asSublated initial f) → (∃ (f : F), maintains p f ∧ asSublated result f) ∧ initial ≠ result
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P F U : Type} (maintains consumesOther dissolves takesShape : P → F → Prop) (divides : P → Prop) (p : P) (initial result : U) (asSublated : U → F → Prop), (@Exists F fun (f : F) => maintains p f) → (∀ (f : F), maintains p f → consumesOther p f) → (∀ (f : F), consumesOther p f → dissolves p f) → (∀ (f : F), dissolves p f → divides p) → (∀ (q : P), divides q → @Exists F fun (g : F) => takesShape q g) → (∀ (f g : F), maintains p f → dissolves p f → takesShape p g → asSublated result f) → (∀ (f : F), Not (asSublated initial f)) → And (@Exists F fun (f : F) => And (maintains p f) (asSublated result f)) (@Ne U initial result)
~~~

</details>

## S7

`Recheck.PhG.eachSeesTheOther`　[Lean 声明与证明](../checks/PhG.lean#L108) · [原条 0814](../entries/04-PhG.md#0814)

甲对乙有所要求，乙对甲也有所要求。承认的运动在两方实现时，两项要求都由双方实行，双方也各自看见对方在做自己所做的事。

**范围**　第 182 段反复说「每一方」。把两方所提的要求分别记下，既可落在同一项上，也可各有所指。这里只涉及这场行动中的相互看见。

~~~text
∀ {A D : Type} (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop), (∀ (x y : A) (d : D), enacted x y → asks x y d → does x d) → (∀ (x y : A) (d : D), enacted x y → does x d → sees x y d) → (∀ (x y : A) (d : D), sees x y d → does y d) → ∀ {a b : A}, enacted a b → enacted b a → ∀ {d e : D}, asks a b d → asks b a e → (does a d ∧ does b d ∧ sees a b d ∧ sees b a d) ∧ does b e ∧ does a e ∧ sees b a e ∧ sees a b e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A D : Type} (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop), (∀ (x y : A) (d : D), enacted x y → asks x y d → does x d) → (∀ (x y : A) (d : D), enacted x y → does x d → sees x y d) → (∀ (x y : A) (d : D), sees x y d → does y d) → ∀ {a b : A}, enacted a b → enacted b a → ∀ {d e : D}, asks a b d → asks b a e → And (And (does a d) (And (does b d) (And (sees a b d) (sees b a d)))) (And (does b e) (And (does a e) (And (sees b a e) (sees a b e))))
~~~

</details>

## S8

`Recheck.PhG.whatEachDoesOnItself`　[Lean 声明与证明](../checks/PhG.lean#L124) · [原条 0814](../entries/04-PhG.md#0814)

若独立的一方须自己对自己做另一方想在它身上做到的事，双方都独立，且各自都在对方身上实现了一项活动，那么双方也都亲自对自己实行了对方针对自己的那项活动。

**范围**　第 182 段从对方也独立来解释同一件事既是这一方的行动又是对方的行动。把在对方身上实现同单向提出要求分开，后一项不在这里预先算作实现。

~~~text
∀ {A D : Type} (independent : A → Prop) (accomplishes : A → A → D → Prop), (∀ (x y : A) (d : D), independent y → accomplishes x y d → accomplishes y y d) → ∀ {a b : A}, independent a → independent b → (∃ (d : D), accomplishes a b d) → (∃ (e : D), accomplishes b a e) → (∃ (d : D), accomplishes a b d ∧ accomplishes b b d) ∧ ∃ (e : D), accomplishes b a e ∧ accomplishes a a e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A D : Type} (independent : A → Prop) (accomplishes : A → A → D → Prop), (∀ (x y : A) (d : D), independent y → accomplishes x y d → accomplishes y y d) → ∀ {a b : A}, independent a → independent b → (@Exists D fun (d : D) => accomplishes a b d) → (@Exists D fun (e : D) => accomplishes b a e) → And (@Exists D fun (d : D) => And (accomplishes a b d) (accomplishes b b d)) (@Exists D fun (e : D) => And (accomplishes b a e) (accomplishes a a e))
~~~

</details>

## S9

`Recheck.PhG.workAsMiddle`　[Lean 声明与证明](../checks/PhG.lean#L139) · [原条 0817](../entries/04-PhG.md#0817)

只看服役者加工而主人不加工时的享用，两种解释都符合记录。若拿掉服役者的加工，只有一种会失去主人享用这一结果。

**范围**　真假下标改变有无加工，保留主人的不加工。原句的一次并存还没有给出这种依赖。

~~~text
∃ (worker : Bool → Prop), ∃ (lord : Bool → Prop), ∃ (f : Bool → Prop), ∃ (g : Bool → Prop), (∀ (w : Bool), worker w ↔ w = true) ∧ (∀ (w : Bool), ¬lord w) ∧ (worker true ∧ ¬lord true ∧ f true ∧ g true) ∧ Recheck.PhG.throughWork f ∧ ¬Recheck.PhG.throughWork g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (worker : Bool → Prop) => @Exists (Bool → Prop) fun (lord : Bool → Prop) => @Exists (Bool → Prop) fun (f : Bool → Prop) => @Exists (Bool → Prop) fun (g : Bool → Prop) => And (∀ (w : Bool), Iff (worker w) (@Eq Bool w true)) (And (∀ (w : Bool), Not (lord w)) (And (And (worker true) (And (Not (lord true)) (And (f true) (g true)))) (And (Recheck.PhG.throughWork f) (Not (Recheck.PhG.throughWork g)))))
~~~

</details>

## S10

`Recheck.PhG.workedObject`　[Lean 声明与证明](../checks/PhG.lean#L148) · [原条 0817](../entries/04-PhG.md#0817)

若主人享用须有已经加工的物，加工只能出于二者之一，而主人不加工，那么每次享用都以服役者加工为条件。两场合只在第一场有劳动且第一场有享用，便满足依赖检验。

**范围**　“只有这两人能加工”显式排除了现成存货和第三人等解释。这里给必要条件，尚未证明加工总能带来享用。

~~~text
∀ (serves lord formed enjoy : Bool → Prop), (∀ (w : Bool), enjoy w → formed w) → (∀ (w : Bool), formed w → serves w ∨ lord w) → (∀ (w : Bool), ¬lord w) → ¬serves false → enjoy true → (∀ (w : Bool), enjoy w → serves w) ∧ serves true ∧ Recheck.PhG.throughWork enjoy
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (serves lord formed enjoy : Bool → Prop), (∀ (w : Bool), enjoy w → formed w) → (∀ (w : Bool), formed w → Or (serves w) (lord w)) → (∀ (w : Bool), Not (lord w)) → Not (serves false) → enjoy true → And (∀ (w : Bool), enjoy w → serves w) (And (serves true) (Recheck.PhG.throughWork enjoy))
~~~

</details>

## S11

`Recheck.PhG.feelingOnReturn`　[Lean 声明与证明](../checks/PhG.lean#L157) · [原条 0838](../entries/04-PhG.md#0838)

若虔敬中意识的对象作为所感受到的东西进入意识，却还未被它用概念把握，因而对它仍是异己的，而这个对象自在地正是它自身，那么就有同一对象，对它仍异己，对我们却是它自己。

**范围**　第 217 段从对象未经概念把握说到它的异己性，第 218 段从纯粹心情返回自身说到自我感受。用两个关系分别记对它和对我们所呈现的东西。

~~~text
∀ {A O : Type} (felt grasped alienFor selfForUs : A → O → Prop) (a : A), (∃ (o : O), felt a o ∧ ¬grasped a o) → (∀ (o : O), felt a o → ¬grasped a o → alienFor a o) → (∀ (o : O), felt a o → selfForUs a o) → ∃ (o : O), felt a o ∧ alienFor a o ∧ selfForUs a o
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A O : Type} (felt grasped alienFor selfForUs : A → O → Prop) (a : A), (@Exists O fun (o : O) => And (felt a o) (Not (grasped a o))) → (∀ (o : O), felt a o → Not (grasped a o) → alienFor a o) → (∀ (o : O), felt a o → selfForUs a o) → @Exists O fun (o : O) => And (felt a o) (And (alienFor a o) (selfForUs a o))
~~~

</details>

## S12

`Recheck.PhG.speakingAccordingToConviction`　[Lean 声明与证明](../checks/PhG.lean#L167) · [原条 0855](../entries/04-PhG.md#0855)

原先的命令要求说真话，修订后只依发言时的所知所信。若所信可以有误，且在有误的这一次仍依其所信说出，那么确有合乎新措辞的发言没有说出真话。

**范围**　第 424 段说如此一来，说出真理便听凭知识与确信的偶然性。这里把说错的可能情形列为前提，只对实际说出的那句话立论。

~~~text
∀ {U C : Type} (says believes : U → C → Prop) (trueOf : C → Prop) (conforms speaksTruly : U → Prop), (∃ (u : U), ∃ (c : C), says u c ∧ believes u c ∧ ¬trueOf c) → (∀ (u : U) (c : C), says u c → believes u c → conforms u) → (∀ (u : U) (c : C), speaksTruly u → says u c → trueOf c) → (∃ (u : U), conforms u ∧ ¬speaksTruly u) ∧ ¬∀ (u : U), conforms u → speaksTruly u
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {U C : Type} (says believes : U → C → Prop) (trueOf : C → Prop) (conforms speaksTruly : U → Prop), (@Exists U fun (u : U) => @Exists C fun (c : C) => And (says u c) (And (believes u c) (Not (trueOf c)))) → (∀ (u : U) (c : C), says u c → believes u c → conforms u) → (∀ (u : U) (c : C), speaksTruly u → says u c → trueOf c) → And (@Exists U fun (u : U) => And (conforms u) (Not (speaksTruly u))) (Not (∀ (u : U), conforms u → speaksTruly u))
~~~

</details>

## S13

`Recheck.PhG.knowledgeAddedToTheCommand`　[Lean 声明与证明](../checks/PhG.lean#L180) · [原条 0855](../entries/04-PhG.md#0855)

若为了排除所知所信的偶然性，又要求先取得关于真理的知识，而这项要求承认说者尚不能直接说出真理，那么这次修订便同起初假定的直接能力相冲突。

**范围**　第 424 段末从「应当知道」转到「还不会直接说出」。后一层是黑格尔对这次修订的解释，限于健全理性原先自认已经具有的能力。

~~~text
∀ {A : Type} (revised mustAcquire immediate : A → Prop), (∀ (a : A), revised a → mustAcquire a) → (∀ (a : A), mustAcquire a → ¬immediate a) → ∀ (a : A), revised a → mustAcquire a ∧ ¬immediate a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (revised mustAcquire immediate : A → Prop), (∀ (a : A), revised a → mustAcquire a) → (∀ (a : A), mustAcquire a → Not (immediate a)) → ∀ (a : A), revised a → And (mustAcquire a) (Not (immediate a))
~~~

</details>

## S14

`Recheck.PhG.theHiddenPowerAfterTheDeed`　[Lean 声明与证明](../checks/PhG.lean#L190) · [原条 0857](../entries/04-PhG.md#0857)

若行动起初未见另一项法的效力，履行一方却因两项法的内在联系而侵犯并唤起另一方，这一唤起又让行动者认识到自己已经侵犯对方，那么行动前没有认出的法也能在行动做成以后显露。

**范围**　第 469 段说受侵犯的力量在事情做成后才出现，接着举儿子没有认出被他杀死的人是父亲。第 470 段另说安提戈涅早已知道对面的禁令。

~~~text
∀ {D L : Type} (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils injures rouses knownBefore knownAfter : D → L → Prop) (d : D) (l m : L), united l m → executesAgainst d l m → (∀ (x : D) (a b : L), executesAgainst x a b → fulfils x a ∧ injures x b) → (∀ (x : D) (a b : L), united a b → fulfils x a → injures x b → rouses x b) → ¬knownBefore d m → (∀ (x : D) (b : L), injures x b → rouses x b → knownAfter x b) → ¬knownBefore d m ∧ injures d m ∧ knownAfter d m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D L : Type} (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils injures rouses knownBefore knownAfter : D → L → Prop) (d : D) (l m : L), united l m → executesAgainst d l m → (∀ (x : D) (a b : L), executesAgainst x a b → And (fulfils x a) (injures x b)) → (∀ (x : D) (a b : L), united a b → fulfils x a → injures x b → rouses x b) → Not (knownBefore d m) → (∀ (x : D) (b : L), injures x b → rouses x b → knownAfter x b) → And (Not (knownBefore d m)) (And (injures d m) (knownAfter d m))
~~~

</details>

## S15

`Recheck.PhG.provisionForTheWholeOfLife`　[Lean 声明与证明](../checks/PhG.lean#L206) · [原条 0879](../entries/04-PhG.md#0879)

若有意识者须为自己的整个生活作准备，为整个生活作准备便须有持久的财物，而仅在需要时偶然分得供眼前使用的东西并未确保持久的财物，那么这种给予即使能满足眼前的需要，也没有达到为整个生活作准备的要求。

**范围**　第 430 段先谈无主物遇有需要便归个别者立即使用，再说有意识者必须把自己的需要表象为普遍的。这一步引出持久安排及公有财物的分取。

~~~text
∀ {A : Type} (conscious presentUse durable adequate : A → Prop), (∀ (a : A), conscious a → adequate a → durable a) → (∀ (a : A), presentUse a → ¬durable a) → (∃ (a : A), conscious a ∧ presentUse a) → ∃ (a : A), conscious a ∧ presentUse a ∧ ¬adequate a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (conscious presentUse durable adequate : A → Prop), (∀ (a : A), conscious a → adequate a → durable a) → (∀ (a : A), presentUse a → Not (durable a)) → (@Exists A fun (a : A) => And (conscious a) (presentUse a)) → @Exists A fun (a : A) => And (conscious a) (And (presentUse a) (Not (adequate a)))
~~~

</details>

## S16

`Recheck.PhG.individualAndGrave`　[Lean 声明与证明](../checks/PhG.lean#L216) · [原条 0933](../entries/04-PhG.md#0933)

设所寻的个别者曾经出现，已在时间中消逝，仍远在别处，而坟墓本身在眼下可以找到，那么坟墓同所寻的个别者有别。若这种现实不能让人长久占有，那么能见到坟墓也不等于可以保有它。

**范围**　接读第 212 段与第 217 段。个别者的时间与空间规定沿用第 839 项。坟墓的可见与能否长久保有分开记。

~~~text
∀ {O T : Type} (sought : O → Prop) (appeared vanished remote presentHere presentNow : O → T → Prop) (before : T → T → Prop) (now : T) (actual lasting : O → Prop), (∀ (x : O), sought x → ∃ (t : T), before t now ∧ appeared x t ∧ remote x t) → (∀ (x : O) (t : T), sought x → before t now → appeared x t → vanished x now) → (∀ (x : O) (t : T), sought x → before t now → remote x t → remote x now) → (∀ (x : O), presentHere x now → ¬remote x now) → (∀ (x : O), presentNow x now → ¬vanished x now) → ∀ {x grave : O}, sought x → presentHere grave now → actual grave → (∀ (g : O), actual g → ¬lasting g) → (∃ (t : T), before t now ∧ appeared x t) ∧ ¬presentNow x now ∧ grave ≠ x ∧ presentHere grave now ∧ ¬lasting grave
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {O T : Type} (sought : O → Prop) (appeared vanished remote presentHere presentNow : O → T → Prop) (before : T → T → Prop) (now : T) (actual lasting : O → Prop), (∀ (x : O), sought x → @Exists T fun (t : T) => And (before t now) (And (appeared x t) (remote x t))) → (∀ (x : O) (t : T), sought x → before t now → appeared x t → vanished x now) → (∀ (x : O) (t : T), sought x → before t now → remote x t → remote x now) → (∀ (x : O), presentHere x now → Not (remote x now)) → (∀ (x : O), presentNow x now → Not (vanished x now)) → ∀ {x grave : O}, sought x → presentHere grave now → actual grave → (∀ (g : O), actual g → Not (lasting g)) → And (@Exists T fun (t : T) => And (before t now) (appeared x t)) (And (Not (presentNow x now)) (And (@Ne O grave x) (And (presentHere grave now) (Not (lasting grave)))))
~~~

</details>

## S17

`Recheck.PhG.discipline`　[Lean 声明与证明](../checks/PhG.lean#L239) · [原条 0820](../entries/04-PhG.md#0820)

在已经同时服役和塑形的范围，至少有一项真正做成时，每一项都达到三者结合的标准，恰好要求全局的震动。若只取局部成功，仍不能推出所有范围都已受这种训练。

**范围**　把对全体存在的震动写作一个条件，服役和塑形随工作而变。三者相联的解释在这里仍按定义，另行证明的是实际发生和范围。

~~~text
∀ {X : Type} (shaken : Prop) (service forms : X → Prop), (∃ (x : X), service x ∧ forms x) → ((∀ (x : X), service x → forms x → Recheck.PhG.transformed shaken service forms x) ↔ shaken) ∧ ∃ (s : Bool → Prop), ∃ (f : Bool → Prop), Recheck.PhG.transformed True s f true ∧ ¬Recheck.PhG.transformed True s f false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (shaken : Prop) (service forms : X → Prop), (@Exists X fun (x : X) => And (service x) (forms x)) → And (Iff (∀ (x : X), service x → forms x → @Recheck.PhG.transformed X shaken service forms x) shaken) (@Exists (Bool → Prop) fun (s : Bool → Prop) => @Exists (Bool → Prop) fun (f : Bool → Prop) => And (@Recheck.PhG.transformed Bool True s f true) (Not (@Recheck.PhG.transformed Bool True s f false)))
~~~

</details>

## S18

`Recheck.PhG.formAndRemoval`　[Lean 声明与证明](../checks/PhG.lean#L249) · [原条 0819](../entries/04-PhG.md#0819)

若劳动者通过否定给物以持久的形式，能在这形式中认出自己，并且每次赋形也取消原先同他相对的形状，那么能就同一件物说出留下的是何种形式、从中认出谁的活动、取消的又是哪一个形状。

**范围**　第 195 段通过物对劳动者的独立性说明形式的持存。第 196 段把认出自己的活动同取消对立的形状连起来。两处都以正在加工的这件物为准。

~~~text
∀ {A O F : Type} (a : A) (works negates stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O → F → Prop) (recognizes removes : A → O → F → Prop) (opposed : O → F → Prop), (∃ (o : O), works a o) → (∀ (o : O), works a o → negates a o ∧ stands a o) → (∀ (o : O), negates a o → stands a o → ∃ (f : F), gives a o f) → (∀ (o : O) (f : F), stands a o → gives a o f → lasts o f) → (∀ (o : O) (f : F), gives a o f → lasts o f → recognizes a o f) → (∀ (o : O) (f : F), gives a o f → ∃ (g : F), opposed o g ∧ removes a o g) → ∃ (o : O), ∃ (f : F), ∃ (g : F), works a o ∧ gives a o f ∧ lasts o f ∧ recognizes a o f ∧ opposed o g ∧ removes a o g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A O F : Type} (a : A) (works negates stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O → F → Prop) (recognizes removes : A → O → F → Prop) (opposed : O → F → Prop), (@Exists O fun (o : O) => works a o) → (∀ (o : O), works a o → And (negates a o) (stands a o)) → (∀ (o : O), negates a o → stands a o → @Exists F fun (f : F) => gives a o f) → (∀ (o : O) (f : F), stands a o → gives a o f → lasts o f) → (∀ (o : O) (f : F), gives a o f → lasts o f → recognizes a o f) → (∀ (o : O) (f : F), gives a o f → @Exists F fun (g : F) => And (opposed o g) (removes a o g)) → @Exists O fun (o : O) => @Exists F fun (f : F) => @Exists F fun (g : F) => And (works a o) (And (gives a o f) (And (lasts o f) (And (recognizes a o f) (And (opposed o g) (removes a o g)))))
~~~

</details>
