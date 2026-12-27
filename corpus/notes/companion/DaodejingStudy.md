# 《道德经》　万物的生成、百姓的生活与王弼的读法　·　DaodejingStudy

[校记与原典位置](../DaodejingStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/DaodejingStudy.lean)

## S1

`Recheck.DaodejingStudy.spaceForEach`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L8)

假定每一物的使用都有相应部位留空的要求。既然车、器、室各有其用，三物各自所需的部位就都留有空处。

**范围**　第十一章三次「當其無」。所需部位随车、器、室而定。这里只就这三物合读王注「皆以無為用」。

~~~text
∀ {S : Type} (need free : Recheck.DaodejingStudy.Artifact → S → Prop) (usable : Recheck.DaodejingStudy.Artifact → Prop), (∀ (a : Recheck.DaodejingStudy.Artifact), usable a → ∀ (s : S), need a s → free a s) → usable Recheck.DaodejingStudy.Artifact.cart → usable Recheck.DaodejingStudy.Artifact.vessel → usable Recheck.DaodejingStudy.Artifact.room → ∀ (a : Recheck.DaodejingStudy.Artifact) (s : S), need a s → free a s
~~~

## S2

`Recheck.DaodejingStudy.commonHub`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L19)

若毂中空便能受物，毂具有实体又能受物便可统三十辐，那么有一毂具实而中空，就有一毂具实、能受物，三十辐都与它相接。

**范围**　第十一章注「以其無能受物之故」。三十是经文所举辐数，同一个毂贯穿受物和统众两步。

~~~text
∀ {H : Type} (solid hollow receives : H → Prop) (joined : Fin 30 → H → Prop), (∀ (h : H), hollow h → receives h) → (∀ (h : H), solid h → receives h → ∀ (i : Fin 30), joined i h) → (∃ (h : H), solid h ∧ hollow h) → ∃ (h : H), solid h ∧ receives h ∧ ∀ (i : Fin 30), joined i h
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {H : Type} (solid hollow receives : H → Prop) (joined : Fin 30 → H → Prop), (∀ (h : H), hollow h → receives h) → (∀ (h : H), solid h → receives h → ∀ (i : Fin 30), joined i h) → (@Exists H fun (h : H) => And (solid h) (hollow h)) → @Exists H fun (h : H) => And (solid h) (And (receives h) (∀ (i : Fin 30), joined i h))
~~~

</details>

## S3

`Recheck.DaodejingStudy.originAndNames`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L32)

若在首、在终两处所出都是玄，一处称始，另一处称母，始与母二名有别，那么两处确有共同所出，所称的名字又各异。

**范围**　第一章王注以「在首」「在終」说明所施，以玄说明所出。篇首的无名、有名又把始、母分别联系到未形和长育。

~~~text
∀ {X N Y : Type} (origin : X → Y → Prop) (called : X → N) (first last : X) (dark : Y) (beginning mother : N), origin first dark → origin last dark → called first = beginning → called last = mother → beginning ≠ mother → (∃ (x : Y), origin first x ∧ origin last x) ∧ called first ≠ called last
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X N Y : Type} (origin : X → Y → Prop) (called : X → N) (first last : X) (dark : Y) (beginning mother : N), origin first dark → origin last dark → @Eq N (called first) beginning → @Eq N (called last) mother → @Ne N beginning mother → And (@Exists Y fun (x : Y) => And (origin first x) (origin last x)) (@Ne N (called first) (called last))
~~~

</details>

## S4

`Recheck.DaodejingStudy.observingStartAndEnd`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L41)

若常无欲而空虚可观妙，观妙可见物之始，常有欲可观徼，观徼可见物之终，便可分别由前一条件观始、由后一条件观终。

**范围**　第一章王注训徼为「歸終」。以能观为限，两处各随经文所列条件。

~~~text
∀ {X : Type} (empty desiring subtle limit start finish : X → Prop), (∀ (x : X), empty x → subtle x) → (∀ (x : X), desiring x → limit x) → (∀ (x : X), subtle x → start x) → (∀ (x : X), limit x → finish x) → (∀ (x : X), empty x → start x) ∧ ∀ (x : X), desiring x → finish x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (empty desiring subtle limit start finish : X → Prop), (∀ (x : X), empty x → subtle x) → (∀ (x : X), desiring x → limit x) → (∀ (x : X), subtle x → start x) → (∀ (x : X), limit x → finish x) → And (∀ (x : X), empty x → start x) (∀ (x : X), desiring x → finish x)
~~~

</details>

## S5

`Recheck.DaodejingStudy.calledDao`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L49)

若定名须有形可定，混成者无形，又据万物皆由它而取字为道，那么它无此种名可定，而所字正是道。

**范围**　第二十五章「道取於無物而不由也」。万物皆由之是取字的根据，名限于王弼说的定形之名。

~~~text
∀ {X N Thing : Type} (shaped : X → Prop) (names styles : X → N → Prop) (via : Thing → X → Prop) (d : X) (tao : N), (∀ (x : X) (n : N), names x n → shaped x) → ¬shaped d → ((∀ (t : Thing), via t d) → styles d tao) → (∀ (t : Thing), via t d) → (¬∃ (n : N), names d n) ∧ styles d tao
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X N Thing : Type} (shaped : X → Prop) (names styles : X → N → Prop) (via : Thing → X → Prop) (d : X) (tao : N), (∀ (x : X) (n : N), names x n → shaped x) → Not (shaped d) → ((∀ (t : Thing), via t d) → styles d tao) → (∀ (t : Thing), via t d) → And (Not (@Exists N fun (n : N) => names d n)) (styles d tao)
~~~

</details>

## S6

`Recheck.DaodejingStudy.traceToDao`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L61)

若物之生、功之成都各有所由，凡有所由者推至尽处皆由乎道，那么取物之生或功之成，便都可说既有所由，推到尽处又都由道。

**范围**　第五十一章「推而極之」。所由可随所论的事而变，归到道的一步据注中另给的总说。

~~~text
∀ {X Y : Type} (birth achievement : X → Prop) (via ultimate : X → Y → Prop) (dao : Y), (∀ (x : X), birth x → ∃ (y : Y), via x y) → (∀ (x : X), achievement x → ∃ (y : Y), via x y) → (∀ (x : X), (∃ (y : Y), via x y) → ultimate x dao) → ∀ (x : X), birth x ∨ achievement x → (∃ (y : Y), via x y) ∧ ultimate x dao
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X Y : Type} (birth achievement : X → Prop) (via ultimate : X → Y → Prop) (dao : Y), (∀ (x : X), birth x → @Exists Y fun (y : Y) => via x y) → (∀ (x : X), achievement x → @Exists Y fun (y : Y) => via x y) → (∀ (x : X), (@Exists Y fun (y : Y) => via x y) → ultimate x dao) → ∀ (x : X), Or (birth x) (achievement x) → And (@Exists Y fun (y : Y) => via x y) (ultimate x dao)
~~~

</details>

## S7

`Recheck.DaodejingStudy.orderOfGrowth`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L71)

若每一物的生、畜、形、成依次在后，先后可以传递，那么就同一物说，生先于形，畜先于成，生也先于成。

**范围**　第五十一章注连用三个「而後」。用先后的传递性接起相邻各步，始终取同一物。

~~~text
∀ {X T : Type} (before : T → T → Prop) (born nourished formed complete : X → T), (∀ (i j k : T), before i j → before j k → before i k) → (∀ (x : X), before (born x) (nourished x) ∧ before (nourished x) (formed x) ∧ before (formed x) (complete x)) → ∀ (x : X), before (born x) (formed x) ∧ before (nourished x) (complete x) ∧ before (born x) (complete x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X T : Type} (before : T → T → Prop) (born nourished formed complete : X → T), (∀ (i j k : T), before i j → before j k → before i k) → (∀ (x : X), And (before (born x) (nourished x)) (And (before (nourished x) (formed x)) (before (formed x) (complete x)))) → ∀ (x : X), And (before (born x) (formed x)) (And (before (nourished x) (complete x)) (before (born x) (complete x)))
~~~

</details>

## S8

`Recheck.DaodejingStudy.honoringDaoAndDe`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L85)

万物有所得必由道，失其德便受害。若前者使万物不得不尊道，后者使万物不得不贵德，则万物皆尊道而贵德。

**范围**　第五十一章王注据文求堂本原页七二。「故不得不尊」「故不得不貴」各给一步，电子录文在这里字序有异。

~~~text
∀ {X : Type} (gain viaDao loseDe harm honorDao valueDe : X → Prop), (∀ (x : X), gain x → viaDao x) → (∀ (x : X), loseDe x → harm x) → (∀ (x : X), (gain x → viaDao x) → honorDao x) → (∀ (x : X), (loseDe x → harm x) → valueDe x) → ∀ (x : X), honorDao x ∧ valueDe x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (gain viaDao loseDe harm honorDao valueDe : X → Prop), (∀ (x : X), gain x → viaDao x) → (∀ (x : X), loseDe x → harm x) → (∀ (x : X), (gain x → viaDao x) → honorDao x) → (∀ (x : X), (loseDe x → harm x) → valueDe x) → ∀ (x : X), And (honorDao x) (valueDe x)
~~~

</details>

## S9

`Recheck.DaodejingStudy.goodPreserved`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L97)

设各人都有其所长，也都依其所长受到对待。若这样就能善待各人，又以人人得善待解释无弃人，便可从各因其用推出人人得善待，无一人被舍弃。

**范围**　第四十九章「善不失」。联系前句「吾亦善之」，把善读作善待人。由此接到「德善」下的「無棄人也」是这里的连读。

~~~text
∀ {P Use : Type} (suited followed : P → Use → Prop) (treatedWell discarded : P → Prop), (∀ (p : P), ∃ (u : Use), suited p u ∧ followed p u) → (∀ (p : P) (u : Use), suited p u → followed p u → treatedWell p) → ((∀ (p : P), treatedWell p) → ¬∃ (p : P), discarded p) → (∀ (p : P), treatedWell p) ∧ ¬∃ (p : P), discarded p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P Use : Type} (suited followed : P → Use → Prop) (treatedWell discarded : P → Prop), (∀ (p : P), @Exists Use fun (u : Use) => And (suited p u) (followed p u)) → (∀ (p : P) (u : Use), suited p u → followed p u → treatedWell p) → ((∀ (p : P), treatedWell p) → Not (@Exists P fun (p : P) => discarded p)) → And (∀ (p : P), treatedWell p) (Not (@Exists P fun (p : P) => discarded p))
~~~

</details>

## S10

`Recheck.DaodejingStudy.actingFromOneself`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L111)

若居上者无所察便无人须避，无所求便无人须应，既无须躲避又无须迎合就能用其情，那么居上者无所察求，百姓便各用其情。

**范围**　第四十九章长注。这里依前文解释「應」，专指揣摩上意而迎合。

~~~text
∀ {P : Type} (inspect demand : Prop) (avoid comply express : P → Prop), (¬inspect → ∀ (p : P), ¬avoid p) → (¬demand → ∀ (p : P), ¬comply p) → (∀ (p : P), ¬avoid p → ¬comply p → express p) → ¬inspect → ¬demand → ∀ (p : P), express p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type} (inspect demand : Prop) (avoid comply express : P → Prop), (Not inspect → ∀ (p : P), Not (avoid p)) → (Not demand → ∀ (p : P), Not (comply p)) → (∀ (p : P), Not (avoid p) → Not (comply p) → express p) → Not inspect → Not demand → ∀ (p : P), express p
~~~

</details>

## S11

`Recheck.DaodejingStudy.afraidToDiffer`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L119)

依王注，到了不敢相异的地步，每人都不肯用其情。若果真不敢相异，便找不到肯用其情的人。

**范围**　第四十九章「莫肯」落在肯不肯用其情。这里把逐人说的不肯合为无人肯。

~~~text
∀ {P : Type} (afraid : Prop) (willing : P → Prop), (afraid → ∀ (p : P), ¬willing p) → afraid → ¬∃ (p : P), willing p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type} (afraid : Prop) (willing : P → Prop), (afraid → ∀ (p : P), Not (willing p)) → afraid → Not (@Exists P fun (p : P) => willing p)
~~~

</details>

## S12

`Recheck.DaodejingStudy.speechAndAction`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L127)

若无所察求使人无须躲避迎合，因而各用其情，又若各用其情便能就所知而言、就所能而行，那么在无所察求时，每人所言都在其所知以内，所行都在其所能以内。

**范围**　第四十九章长注承「舍其所長，而為其所短」一段。分别记所说的事和所做的事，前者关乎知，后者关乎能。

~~~text
∀ {P A S : Type} (inspect demand : Prop) (avoid comply express : P → Prop) (say know : P → S → Prop) (doAct able : P → A → Prop), (¬inspect → ∀ (p : P), ¬avoid p) → (¬demand → ∀ (p : P), ¬comply p) → (∀ (p : P), ¬avoid p → ¬comply p → express p) → (∀ (p : P), express p → ∀ (s : S), say p s → know p s) → (∀ (p : P), express p → ∀ (a : A), doAct p a → able p a) → ¬inspect → ¬demand → (∀ (p : P) (s : S), say p s → know p s) ∧ ∀ (p : P) (a : A), doAct p a → able p a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P A S : Type} (inspect demand : Prop) (avoid comply express : P → Prop) (say know : P → S → Prop) (doAct able : P → A → Prop), (Not inspect → ∀ (p : P), Not (avoid p)) → (Not demand → ∀ (p : P), Not (comply p)) → (∀ (p : P), Not (avoid p) → Not (comply p) → express p) → (∀ (p : P), express p → ∀ (s : S), say p s → know p s) → (∀ (p : P), express p → ∀ (a : A), doAct p a → able p a) → Not inspect → Not demand → And (∀ (p : P) (s : S), say p s → know p s) (∀ (p : P) (a : A), doAct p a → able p a)
~~~

</details>

## S13

`Recheck.DaodejingStudy.honorBeyondOffice`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L140)

若尚贤显名使所获荣誉超过所任之事，荣过其任又引来相互较量，那么在所说的显名之下，荣誉过于所任，争竞也随之而起。

**范围**　第三章「榮過其任，為而常校」。王弼先以能释贤，以嘉名释尚，再写显名相较的来由。

~~~text
∀ {X : Type} (acclaimed excess rivalry : X → Prop), (∀ (x : X), acclaimed x → excess x) → (∀ (x : X), excess x → rivalry x) → ∀ (x : X), acclaimed x → excess x ∧ rivalry x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (acclaimed excess rivalry : X → Prop), (∀ (x : X), acclaimed x → excess x) → (∀ (x : X), excess x → rivalry x) → ∀ (x : X), acclaimed x → And (excess x) (rivalry x)
~~~

</details>

## S14

`Recheck.DaodejingStudy.stirringAndGuarding`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L149)

若以智术动民使邪心萌动，邪心动后又用相应的巧术防民之伪，那么在这样一次动民之后，便有邪心既动、又以此术相防两件事。

**范围**　第六十五章注的「復」字引出第二次用术。每次所说的防法，指那一回实际施用的防法。

~~~text
∀ {X D : Type} (stir intention : X → Prop) (device : X → D) (guard : X → D → Prop), (∀ (x : X), stir x → intention x) → (∀ (x : X), intention x → guard x (device x)) → ∀ (x : X), stir x → intention x ∧ guard x (device x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X D : Type} (stir intention : X → Prop) (device : X → D) (guard : X → D → Prop), (∀ (x : X), stir x → intention x) → (∀ (x : X), intention x → guard x (device x)) → ∀ (x : X), stir x → And (intention x) (guard x (device x))
~~~

</details>

## S15

`Recheck.DaodejingStudy.evasionAndGuile`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L157)

承前一条动民进而防民的经过。若知所防便随之而避，规避使思虑更密，思虑更密又使奸伪滋长，那么先以智术动民，民又识破这次防法，便会随防而避，思虑愈密，奸伪愈多。

**范围**　第六十五章文求堂本原页九四作「隨防而避之」，电子录文作「防隨而避之」。民识破这次防法是单列的条件。

~~~text
∀ {X D : Type} (stir intention : X → Prop) (device : X → D) (guard known avoid : X → D → Prop) (subtle guile : X → Prop), (∀ (x : X), stir x → intention x) → (∀ (x : X), intention x → guard x (device x)) → (∀ (x : X) (d : D), guard x d → known x d → avoid x d) → (∀ (x : X) (d : D), avoid x d → subtle x) → (∀ (x : X), subtle x → guile x) → ∀ (x : X), stir x → known x (device x) → avoid x (device x) ∧ subtle x ∧ guile x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X D : Type} (stir intention : X → Prop) (device : X → D) (guard known avoid : X → D → Prop) (subtle guile : X → Prop), (∀ (x : X), stir x → intention x) → (∀ (x : X), intention x → guard x (device x)) → (∀ (x : X) (d : D), guard x d → known x d → avoid x d) → (∀ (x : X) (d : D), avoid x d → subtle x) → (∀ (x : X), subtle x → guile x) → ∀ (x : X), stir x → known x (device x) → And (avoid x (device x)) (And (subtle x) (guile x))
~~~

</details>

## S16

`Recheck.DaodejingStudy.joiningAndReceiving`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L174)

经文说大国下小国则取小国，小国下大国则取大国。若前一取指小国来附，后一取指大国相纳，就有大国处下则小国附它，小国处下则大国接纳它。

**范围**　第六十一章。经文两次取都承处下的一方，王注释取时两次都改由另一方作主语。

~~~text
∀ {B S : Type} (down : B → S → Prop) (defer join : S → B → Prop) (takeIn takeSmall : B → S → Prop) (takeLarge : S → B → Prop), (∀ (b : B) (s : S), down b s → takeSmall b s) → (∀ (b : B) (s : S), defer s b → takeLarge s b) → (∀ (b : B) (s : S), takeSmall b s → join s b) → (∀ (b : B) (s : S), takeLarge s b → takeIn b s) → ∀ (b : B) (s : S), (down b s → join s b) ∧ (defer s b → takeIn b s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B S : Type} (down : B → S → Prop) (defer join : S → B → Prop) (takeIn takeSmall : B → S → Prop) (takeLarge : S → B → Prop), (∀ (b : B) (s : S), down b s → takeSmall b s) → (∀ (b : B) (s : S), defer s b → takeLarge s b) → (∀ (b : B) (s : S), takeSmall b s → join s b) → (∀ (b : B) (s : S), takeLarge s b → takeIn b s) → ∀ (b : B) (s : S), And (down b s → join s b) (defer s b → takeIn b s)
~~~

</details>

## S17

`Recheck.DaodejingStudy.quietAndLow`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L184)

若静使之能为下，静而不求又使物自来归，那么在静而不求时，既能为下，又有物自归。

**范围**　第六十一章「天下之牝」。能为下承静字，物自来归还取前句不求。

~~~text
∀ {X : Type} (quiet seek canLower returnTo : X → Prop), (∀ (x : X), quiet x → canLower x) → (∀ (x : X), quiet x → ¬seek x → returnTo x) → ∀ (x : X), quiet x → ¬seek x → canLower x ∧ returnTo x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (quiet seek canLower returnTo : X → Prop), (∀ (x : X), quiet x → canLower x) → (∀ (x : X), quiet x → Not (seek x) → returnTo x) → ∀ (x : X), quiet x → Not (seek x) → And (canLower x) (returnTo x)
~~~

</details>

## S18

`Recheck.DaodejingStudy.aimsOfBoth`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L192)

依经注两处取，若小国来附使大国得以兼畜，大国接纳又使小国得以入事，那么在两国各向对方处下时，大国便得以兼畜，小国也得以入事。

**范围**　第六十一章。把附与纳分别接到两国所欲，是据下文解释「各得其所欲」。

~~~text
∀ {B S : Type} (down : B → S → Prop) (defer join : S → B → Prop) (takeIn support : B → S → Prop) (serve : S → B → Prop) (takeSmall : B → S → Prop) (takeLarge : S → B → Prop), (∀ (b : B) (s : S), down b s → takeSmall b s) → (∀ (b : B) (s : S), defer s b → takeLarge s b) → (∀ (b : B) (s : S), takeSmall b s → join s b) → (∀ (b : B) (s : S), takeLarge s b → takeIn b s) → (∀ (b : B) (s : S), join s b → support b s) → (∀ (b : B) (s : S), takeIn b s → serve s b) → ∀ (b : B) (s : S), down b s → defer s b → support b s ∧ serve s b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B S : Type} (down : B → S → Prop) (defer join : S → B → Prop) (takeIn support : B → S → Prop) (serve : S → B → Prop) (takeSmall : B → S → Prop) (takeLarge : S → B → Prop), (∀ (b : B) (s : S), down b s → takeSmall b s) → (∀ (b : B) (s : S), defer s b → takeLarge s b) → (∀ (b : B) (s : S), takeSmall b s → join s b) → (∀ (b : B) (s : S), takeLarge s b → takeIn b s) → (∀ (b : B) (s : S), join s b → support b s) → (∀ (b : B) (s : S), takeIn b s → serve s b) → ∀ (b : B) (s : S), down b s → defer s b → And (support b s) (serve s b)
~~~

</details>

## S19

`Recheck.DaodejingStudy.preservingAndGathering`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L206)

王注说小国处下能自全，其力不足以令天下来归，又说大国处下则天下来归。合说两国各自处下的结果，小国得以自全，虽不能使天下归附自己，天下却归附了大国。

**范围**　第六十一章末注。「不能令」关乎小国所能促成的事。末句「大者宜為下」是经文的劝告。

~~~text
∀ {B S : Type} (lowSmall intact canDrawAll : S → Prop) (lowGreat allReturn : B → Prop), (∀ (s : S), lowSmall s → intact s) → (∀ (s : S), lowSmall s → ¬canDrawAll s) → (∀ (b : B), lowGreat b → allReturn b) → ∀ (b : B) (s : S), lowGreat b → lowSmall s → intact s ∧ ¬canDrawAll s ∧ allReturn b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B S : Type} (lowSmall intact canDrawAll : S → Prop) (lowGreat allReturn : B → Prop), (∀ (s : S), lowSmall s → intact s) → (∀ (s : S), lowSmall s → Not (canDrawAll s)) → (∀ (b : B), lowGreat b → allReturn b) → ∀ (b : B) (s : S), lowGreat b → lowSmall s → And (intact s) (And (Not (canDrawAll s)) (allReturn b))
~~~

</details>

## S20

`Recheck.DaodejingStudy.smallerStates`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L216)

依经注两处取，若同一大国向所论各小国都处下，那么各小国皆来归附。每个小国若也向这一大国处下，便得到它的接纳。

**范围**　第六十一章。把「天下流之」限定到所论各小国。只有说到接纳时，才用到相应小国处下的条件。

~~~text
∀ {B S : Type} (down : B → S → Prop) (defer join : S → B → Prop) (takeIn takeSmall : B → S → Prop) (takeLarge : S → B → Prop), (∀ (b : B) (s : S), down b s → takeSmall b s) → (∀ (b : B) (s : S), defer s b → takeLarge s b) → (∀ (b : B) (s : S), takeSmall b s → join s b) → (∀ (b : B) (s : S), takeLarge s b → takeIn b s) → ∀ (b : B), (∀ (s : S), down b s) → ∀ (s : S), join s b ∧ (defer s b → takeIn b s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B S : Type} (down : B → S → Prop) (defer join : S → B → Prop) (takeIn takeSmall : B → S → Prop) (takeLarge : S → B → Prop), (∀ (b : B) (s : S), down b s → takeSmall b s) → (∀ (b : B) (s : S), defer s b → takeLarge s b) → (∀ (b : B) (s : S), takeSmall b s → join s b) → (∀ (b : B) (s : S), takeLarge s b → takeIn b s) → ∀ (b : B), (∀ (s : S), down b s) → ∀ (s : S), And (join s b) (defer s b → takeIn b s)
~~~

</details>

## S21

`Recheck.DaodejingStudy.injuryAfterSettlement`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L233)

若不明理其契会招致大怨，以德和大怨后仍有人伤未复，伤未复又会留下余怨，那么从失于理契到以德调和这一件事，便可看出大怨已生，仍有人伤未复而心留余怨。

**范围**　第七十九章把「其傷不復」接到「有餘怨」。这里把伤与余怨落在同一件事的同一个受伤者身上。

~~~text
∀ {P Case : Type} (neglected large reconciled : Case → Prop) (injured healed resentment : Case → P → Prop), (∀ (c : Case), neglected c → large c) → (∀ (c : Case), large c → reconciled c → ∃ (p : P), injured c p ∧ ¬healed c p) → (∀ (c : Case) (p : P), injured c p → ¬healed c p → resentment c p) → ∀ (c : Case), neglected c → reconciled c → large c ∧ ∃ (p : P), injured c p ∧ ¬healed c p ∧ resentment c p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P Case : Type} (neglected large reconciled : Case → Prop) (injured healed resentment : Case → P → Prop), (∀ (c : Case), neglected c → large c) → (∀ (c : Case), large c → reconciled c → @Exists P fun (p : P) => And (injured c p) (Not (healed c p))) → (∀ (c : Case) (p : P), injured c p → Not (healed c p) → resentment c p) → ∀ (c : Case), neglected c → reconciled c → And (large c) (@Exists P fun (p : P) => And (injured c p) (And (Not (healed c p)) (resentment c p)))
~~~

</details>

## S22

`Recheck.DaodejingStudy.mindingTheTally`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L248)

若有德者念思其契，念契意在防备招怨的来由，有德者又不打算等怨生以后责人，那么他念契时所注意的是怨之所由生，心思也没有用在事后责人上。

**范围**　第七十九章电子录文作「不念怨生而後責於人也」，据念字说用心。文求堂本原页一〇七作「不令怨生」。

~~~text
∀ {P : Type} (virtuous mindful attendOrigin intendBlame : P → Prop), (∀ (p : P), virtuous p → mindful p) → (∀ (p : P), mindful p → attendOrigin p) → (∀ (p : P), virtuous p → ¬intendBlame p) → ∀ (p : P), virtuous p → mindful p ∧ attendOrigin p ∧ ¬intendBlame p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type} (virtuous mindful attendOrigin intendBlame : P → Prop), (∀ (p : P), virtuous p → mindful p) → (∀ (p : P), mindful p → attendOrigin p) → (∀ (p : P), virtuous p → Not (intendBlame p)) → ∀ (p : P), virtuous p → And (mindful p) (And (attendOrigin p) (Not (intendBlame p)))
~~~

</details>

## S23

`Recheck.DaodejingStudy.sharedJudgment`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L257)

小怨不足报，大怨为天下所欲诛。若顺着这一共同的欲诛之意就算顺天下所同，顺天下所同即为德，那么小怨仍只说不足报。论大怨，天下有欲诛之意，若顺着这一意愿，便可称德。

**范围**　第六十三章王注。由「欲誅」到「所同」是按前后两句连读。欲诛记众人所欲，执行何种处分另须根据。

~~~text
∀ {Case : Type} (small great insufficient wantPunishment followWish followCommon virtue : Case → Prop), (∀ (c : Case), small c → insufficient c) → (∀ (c : Case), great c → wantPunishment c) → (∀ (c : Case), wantPunishment c → followWish c → followCommon c) → (∀ (c : Case), followCommon c → virtue c) → (∀ (c : Case), small c → insufficient c) ∧ ∀ (c : Case), great c → wantPunishment c ∧ (followWish c → virtue c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Case : Type} (small great insufficient wantPunishment followWish followCommon virtue : Case → Prop), (∀ (c : Case), small c → insufficient c) → (∀ (c : Case), great c → wantPunishment c) → (∀ (c : Case), wantPunishment c → followWish c → followCommon c) → (∀ (c : Case), followCommon c → virtue c) → And (∀ (c : Case), small c → insufficient c) (∀ (c : Case), great c → And (wantPunishment c) (followWish c → virtue c))
~~~

</details>

## S24

`Recheck.DaodejingStudy.attention`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L275)

从时点 0 到时点 n 都尽到这两项照料，恰好就是在此期间，凡安时皆持守，凡微时皆消散。

**范围**　第六十四章注说「此四者，皆說慎終也」。只取持和散，按从零起算的时点逐一查看。

~~~text
∀ (calm slight hold disperse : Nat → Prop) (n : Nat), Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n ↔ (∀ (j : Nat), j ≤ n → calm j → hold j) ∧ ∀ (j : Nat), j ≤ n → slight j → disperse j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (calm slight hold disperse : Nat → Prop) (n : Nat), Iff (Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n) (And (∀ (j : Nat), @LE.le Nat instLENat j n → calm j → hold j) (∀ (j : Nat), @LE.le Nat instLENat j n → slight j → disperse j))
~~~

</details>

## S25

`Recheck.DaodejingStudy.careAtTheEnd`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L285)

一直照料到时点 n＋1，恰好就是照料到时点 n，并且在末一时点，若安则持，若微则散。

**范围**　第六十四章。试把几成之时列作整段的最后一处，依当时实际遇到的情形来用两项要求。

~~~text
∀ (calm slight hold disperse : Nat → Prop) (n : Nat), Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) (n + 1) ↔ Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n ∧ (calm (n + 1) → hold (n + 1)) ∧ (slight (n + 1) → disperse (n + 1))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (calm slight hold disperse : Nat → Prop) (n : Nat), Iff (Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (And (Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n) (And (calm (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) → hold (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (slight (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) → disperse (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))))
~~~

</details>

## S26

`Recheck.DaodejingStudy.ObjectsOfKnowing.gap`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L311)

若实况就在当前所考虑的可能情形之中，知道自己不知某事，就确实不知此事。

**范围**　第七十一章一读。以所考虑的各情形都成立来解释知。外一层所知的是自己尚不知此事。

~~~text
∀ {W : Type} (can : W → W → Prop) (p : W → Prop) (w : W), can w w → Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w → ¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can p w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (p : W → Prop) (w : W), can w w → @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w → Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can p w)
~~~

</details>

## S27

`Recheck.DaodejingStudy.ObjectsOfKnowing.knowingIgnorance`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L318)

在当前情形知道自己不知某事，等价于在当前看来仍属可能的每种情形中，从那里看都还容许至少一种使此事不成立的情形。

**范围**　第七十一章。按所考虑的情形逐层展开知。由并非处处成立找出一处不成立，使用经典逻辑。

~~~text
∀ {W : Type} (can : W → W → Prop) (p : W → Prop) (w : W), Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w ↔ ∀ (v : W), can w v → ∃ (u : W), can v u ∧ ¬p u
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (p : W → Prop) (w : W), Iff (@Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w) (∀ (v : W), can w v → @Exists W fun (u : W) => And (can v u) (Not (p u)))
~~~

</details>

## S28

`Recheck.DaodejingStudy.ObjectsOfKnowing.firstReading`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L331)

若每一处所考虑的情形都包括该处自身，那么在所有自知不知某事的情形中，排除不知而自认知，与直接排除自认知道此事等价。

**范围**　第七十一章把后一句的知试读作自认知。由自知不知得到确实不知，才可在此范围内略去前一项。

~~~text
∀ {W : Type} (can : W → W → Prop) (p claims : W → Prop), (∀ (w : W), can w w) → ((∀ (w : W), Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w → ¬(¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can p w ∧ claims w)) ↔ ∀ (w : W), Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w → ¬claims w)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (p claims : W → Prop), (∀ (w : W), can w w) → Iff (∀ (w : W), @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w → Not (And (Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can p w)) (claims w))) (∀ (w : W), @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w → Not (claims w))
~~~

</details>

## S29

`Recheck.DaodejingStudy.ObjectsOfKnowing.knowledgeOfLimits`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L341)

若不知道「知之不足任」便有病，病其病又能免于此病，那么病其病时既无此病，也就知道单靠知不足恃。

**范围**　第七十一章注的一种句读。把「知之不足任」整个当作所知的内容，由无病排除不知，再按经典逻辑得到知。文求堂本另断。

~~~text
∀ {W : Type} (can : W → W → Prop) (q ill recognize : W → Prop), (∀ (w : W), ¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can q w → ill w) → (∀ (w : W), recognize w → ¬ill w) → ∀ (w : W), recognize w → ¬ill w ∧ Recheck.DaodejingStudy.ObjectsOfKnowing.knows can q w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (q ill recognize : W → Prop), (∀ (w : W), Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can q w) → ill w) → (∀ (w : W), recognize w → Not (ill w)) → ∀ (w : W), recognize w → And (Not (ill w)) (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can q w)
~~~

</details>

## S30

`Recheck.DaodejingStudy.ObjectsOfKnowing.untrustworthyClaim`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L349)

若实况总在所考虑的情形中，不知而自认知的举动不足凭信，这样不足凭信便是病，病其病又能免病，那么在病其病而又自知不知此事时，便不会自认知之。

**范围**　第七十一章文求堂本原页一〇〇。将「不足任」承接前一举动是试读。经文两处之字据注文补，不能独立用来确定注文的读法。

~~~text
∀ {W : Type} (can : W → W → Prop) (p claims unfit ill recognize : W → Prop), (∀ (w : W), can w w) → (∀ (w : W), ¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can p w ∧ claims w → unfit w) → (∀ (w : W), unfit w → ill w) → (∀ (w : W), recognize w → ¬ill w) → ∀ (w : W), recognize w → Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w → ¬claims w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (p claims unfit ill recognize : W → Prop), (∀ (w : W), can w w) → (∀ (w : W), And (Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can p w)) (claims w) → unfit w) → (∀ (w : W), unfit w → ill w) → (∀ (w : W), recognize w → Not (ill w)) → ∀ (w : W), recognize w → @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w → Not (claims w)
~~~

</details>
