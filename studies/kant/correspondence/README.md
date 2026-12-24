# 康德原文與證明的對讀

[二十一項命題與第三類比](Index.md) · [按各列前提重作的推導](Routes.lean) · [反例與補證](TextTests.lean) · [English guide](#reading-the-proofs)

讀《實踐理性批判》§5，首先遇到的是一道有條件的課題。到了 §7，康德才把根本法則的意識稱為理性的事實。要查閱 [Q06](Index.md#q06) 的證明，卻須從這項意識出發。原書中最先出現的句子，未必就是證明可以直接使用的前提。

[對照索引](Index.md) 依每項推論列出德文定位、學院版頁行、解釋、公式和 Lean 定義。各項短引僅供在原頁查找。解釋欄用自己的話說明原文到公式之間取捨了什麼。點進「按表推導」，可檢查那一列的前提夠不夠用。換一種讀法時，先寫出它改變了哪個條件，再試能否保留原來的結論。若得到反例，回到康德舉例或作區分的地方，考察原文是否容許這個反例。

## 法則意識與自由

[AA 5:30.27–35](https://www.korpora.org/Kant/aa05/030.html) 的證人受死亡威脅。他未必敢保證自己會拒絕作偽證，卻因意識到自己應當拒絕而承認自己能夠拒絕。把這個判斷改寫成他必定拒絕，便會把康德特意留下的行動不確定性抹去。

| 原文與作用 | 本文的判斷 | 對應前提 |
| --- | --- | --- |
| [AA 5:31.24–34](https://www.korpora.org/Kant/aa05/031.html) 的根本法則意識 | 以法則對我的約束為實踐上的出發點 | P0，Fact |
| [AA 5:31.07–13、36–37](https://www.korpora.org/Kant/aa05/031.html) 的純粹理性立法 | 法則意識揭示純粹理性本身能規定意志 | P1，Fact → Power |
| [AA 5:28.31–38](https://www.korpora.org/Kant/aa05/028.html) 至 [5:29.01–09](https://www.korpora.org/Kant/aa05/029.html) 的條件論證 | 把這種規定同感性世界的因果性區分，實踐地肯定自由 | P2，Power → Free |
| [AA 5:29.12–22](https://www.korpora.org/Kant/aa05/029.html) 的第二道課題 | 自由意志排除質料作為法則根據，卻仍可由法則規定。質料與形式窮盡了這裡的選項 | F3，Free → NoMatter ∧ Det。F4，NoMatter → Det → FormAlone |
| [AA 5:33.12–21](https://www.korpora.org/Kant/aa05/033.html) 的積極自由 | 把由立法形式規定意志理解為意志自己的立法 | F5，FormAlone → Aut |
| [AA 5:30.38–39](https://www.korpora.org/Kant/aa05/030.html) 與 [4:447.01–09](https://www.korpora.org/Kant/aa04/447.html) | 自律要求準則可以同時作為普遍立法的原則 | P3，Aut → Test |

其中值得細讀的是 P2 的前件。[§5 的設題](https://www.korpora.org/Kant/aa05/028.html) 有「allein」和「zureichende」。接下來的證明寫到「kein anderer Bestimmungsgrund」，並限定在什麼能充當法則。設 D(g) 表示 g 足以充當該法則的規定根據。把 Power 弱讀成 D(形式)，是刻意提出的一種競爭讀法。它容許 D(質料) 同時成立。這個模型在邏輯上容許的兩項，恰是康德在 [§4，AA 5:27.07–19](https://korpora.org/Kant/aa05/027.html) 已經區分的。若以欲求的對象規定意志，規則便以經驗條件為轉移，失去了普遍法則所要求的必然性。

因而，在客觀立法的範圍內，有理由讀成「只有形式可以充當這一法則的根據」。感性動機仍可能影響實際選擇。[sufficientNotExclusive、exclusionRestores 和 freedomByExclusion](TextTests.lean#L63) 依次給出弱讀的反例、二分條件下的補證和接回 Q06 所需的自由論前提。最後一步仍以 §5 關於感性因果性的論證為根據。單憑排除質料這個邏輯運算得不到先驗自由。

[Q07K](Index.md#q07k) 與 [Q07G](Index.md#q07g) 共用已經肯定的自由。《奠基》第三章另從意志作為一種因果性切入。把 F1、F2 換成 F3、F4、F5，結論相同，讀者卻會失去《奠基》討論因果性與法則關係的那段理由。[selfLegislationNeeded](TextTests.lean#L95) 固定第二批判這條推導中的 P0–P3、F3、F4 和自由，只撤去 F5。模型已滿足由形式獨自規定，仍可使自律為假。這個反例指出 §8 對「自己的立法」的說明在此承擔的工作。改用《奠基》的前提，仍可走另一條路。

## 他人的幸福

[AA 5:34.11–37](https://www.korpora.org/Kant/aa05/034.html) 容許以別人的幸福為意志的對象。把我對此感到的愉悅當作法則效力的條件，就會使義務取決於這種愉悅。在檢驗中固定他人的需要與我提供幫助的能力，只讓我對幫助他人是否感到愉悅發生變化。V(a,i) 指義務對 a 在情形 i 有效。

論文第 7.3 節已指出，若 H 可以是任意謂詞，就可令 H = V。[materialIffFailure](TextTests.lean#L104) 進一步給出構造性等價式。

~~~text
Material(V) ↔ ∃ a i, ¬ V(a,i)
~~~

失效見證本身辨認不出哪個欲求在起作用。現在預先指定 H 為這份愉悅，要求 V 的成立必須伴有 H，並給出同一人在一個情形受約束、另一情形沒有 H 的見證。[FixedDesire](TextTests.lean#L114) 使檢驗有了可反駁的內容。若這人在沒有愉悅時仍受約束，指定的依賴便不成立。這是必要條件的檢驗，尚不足以證明因果關係。哪些事實須保持不變，由解釋者在選取情形時交代。

[fixedRecovery](TextTests.lean#L130) 說明在這個較強的假定下，命題 9 排除質料的那段推導仍然有效。接回自律還要用到 F5 及 [Bridge.recover](../lean/Bridge.lean) 中的解釋條件。

## 客觀相繼

[第一批判的第二類比](Index.md#q04) 討論房子與順流而下的船。保留統覺、範疇、實體持存和同一載體，撤去依規則確定相繼的條件。[orderNeeded](TextTests.lean#L44) 中確有變化發生，Q03 及 Q19 為真，Q04 為假。這解釋了為什麼僅說有某一範疇適用，仍不足以說明客觀先後。

## 回溯的範圍與人性公式的對象

[《純粹理性批判》](Index.md#q05)追溯祖先的例子先給定系列中的一員。把直觀中給定的整體分解為各部分時，給出的東西已不同。康德據此區分兩種回溯（[AA 3:351](https://www.korpora.org/Kant/aa03/351.html)）。Q05 把繼續追問的規則限定在顯象的條件系列。經驗中無從停在絕對無條件者這一點，容許兩種回溯各有其進行方式。

[《奠基》](Index.md#q08)的人性公式明列我自己和每一位他人（[AA 4:429.10–12](https://www.korpora.org/Kant/aa04/429.html)）。在判定他人也出於對我有效的同一理性根據，把自己的存在表象為目的之後，康德才稱這條原則為客觀的。Q08 把這一步的解釋負擔留在 H2。[humanityIncludesSelf](Scope.lean) 從同一條公式分別取出自己和他人的情形。

## 尋找規律與判斷個案

[《判斷力批判》導言](https://www.korpora.org/kant/aa05/180.html) 指出，即使知道每個變化都有原因，我們仍可能面對彼此差異太大、無法歸類的經驗規律。若不預設自然與我們的認識能力相合，探究者就失去把各種經驗組織起來的線索（[AA 5:185.14–34](https://www.korpora.org/Kant/aa05/185.html)）。[Q13](Index.md#q13) 中，lawReflection 包含反思與考察特殊經驗規律兩項。[reflectionRange](Scope.lean) 讓第二項在另一次反思中缺席，此時無須承擔尋找經驗規律的預設。

J1 和 J2 講探究的方向和它要求的預設。另一推導 A5 取原文「缺少預設便失去線索」的意思。已要求有線索，否認預設就導致矛盾。[proveQ13_2](../lean/KantActivity.lean) 用經典反證法從這一步得到肯定的結論。

[§38](https://www.korpora.org/Kant/aa05/290.html) 談個案時明說涵攝可能失誤。即使人們共有使認識得以傳達的主觀條件，我仍可能把一次判斷錯當作那些條件在此得到滿足的例子。[Q14](Index.md#q14) 將正確涵攝另列為 Correct。[applicationCanFail](Scope.lean) 讓兩次判斷共用一般條件，只有一次具備正確涵攝的根據。原則在這個模型裡仍然有效。

## 從自然到自由

導言第二節提出自由法則所要求的目的須在感性世界實現（[AA 5:176.05–09](https://www.korpora.org/Kant/aa05/176.html)）。第九節從實現的條件談起。自然可以妨礙自由行動在現象界的效果。為了能設想終極目的依自然規律實現，便須思考自然的規律性如何容許這一效果（[AA 5:195](https://www.korpora.org/Kant/aa05/195.html) 至 [196.01–11](https://www.korpora.org/Kant/aa05/196.html)）。

接下來的「eben demselben」回指同一基底。知性留下它未規定，判斷力使它具有可規定性，理性通過實踐法則規定它。康德接著說判斷力使過渡成為可能。[Q16](Index.md#q16) 把這一段逐案重建。Final 指向自由法則要求的終極目的，Concerns 表明探究關乎該目的在自然中實現的條件。它只記探究的對象，尚未判定實現是否可能。same 和 link 也以這一關係為前提。

[transitionRange](Scope.lean) 用兩個索引分別標記兩組讀法及探究，保留全部過渡前提。兩組各自成立，交換配對後沒有過渡。這個例子檢查逐案表示時量詞的範圍。原文用單數談終極目的，模型中的兩個索引沒有把兩個目的歸給康德。

[linkNeeded](TextTests.lean#L149) 保留同一基底、可規定性、實踐規定和這次探究與目的的關係，只移去 link。這時 Q16 可以失敗。第五節引入的保存條件另問，接受下一項要求時能否保有已滿足的要求。

## Reading the proofs

The argument for [Q13](Index.md#q13) concerns reflection on particular empirical laws. The alternative A5 uses Kant’s explanation of why inquiry needs a guiding thread at AA 5:185. [Q14](Index.md#q14) requires correct subsumption in a particular judgment. In [Q16](Index.md#q16) an inquiry must concern the natural conditions for realizing the final end. The relation records the subject matter of the inquiry, leaving the possibility of realization to the argument. [Scope.lean](Scope.lean) includes a two-pair model. Two indices distinguish interpretations of the final end and their associated inquiries. Each pair supports the transition, while exchanging partners fails. The two indices carry no implication that Kant recognizes two final ends.

Each [entry](Index.md) begins with a short German locator and links to the relevant pages of the Bonn Kant corpus. The AA line numbers refer to the printed text. Compare the distinction drawn in the passage with the domain, antecedent and conclusion of the formula. The proof column opens a Lean example built from the premise list. A successful derivation establishes sufficiency. A separate countermodel can establish the need for a premise relative to the other inputs held fixed.

For [Q06](Index.md#q06), §5 asks a conditional question before §7 supplies the practical starting point. The order of proof therefore differs from Kant’s exposition. In AA 5:28–29 read “sufficient” first as allowing the form and matter of a maxim each to suffice. The proof then requires an exclusion this reading fails to provide. The argument of §4 gives a reason to exclude matter as a ground of objective legislation. The remaining appeal to independence from sensible causation is explicit in [freedomByExclusion](TextTests.lean#L72). Compare the steps from freedom in the [second Critique](Index.md#q07k) with those in the [Groundwork](Index.md#q07g).

The tests in [TextTests.lean](TextTests.lean) also isolate the role of objective order in Q04, self-legislation in Q07 and the transition clause in Q16. For §7.3, an unrestricted predicate of desire may be chosen to coincide with validity. The restricted test instead fixes a particular predicate and compares settings for one agent. Holding need and ability constant is an interpretive condition on the settings. A dependence of validity on the stipulated predicate is stronger than failure of validity somewhere.

Run `python3 -B verify.py` from [studies/kant](../). The command checks all 23 derivations, the 13 supplementary results, the five scope checks and the paper’s own audit. It compares the generated pages with the source data offline. It does not download the German pages or judge translations. To change a reading, edit [passages.json](passages.json) and, if necessary, [ProofIndex.csv](../lean/ProofIndex.csv). Regenerate the index and examples with `python3 -B correspondence/build.py --write` and repeat the checks. The fragment after a page URL in the data stores a printed line span. The rendered links open the whole page.
