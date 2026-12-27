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

## 尋找特殊經驗規律

[《判斷力批判》導言](https://www.korpora.org/Kant/aa05/183.html#z07) 指出，即使知道每個變化都有原因，我們仍可能面對彼此差異太大、無法歸類的經驗規律。若不預設自然與我們的認識能力相合，探究者就失去把各種經驗組織起來的線索（[AA 5:185.13–34](https://www.korpora.org/Kant/aa05/185.html#z13)）。[Q13](Index.md#q13) 中，lawReflection 包含反思與考察特殊經驗規律兩項。[reflectionRange](Scope.lean) 讓第二項在另一次反思中缺席，此時無須承擔尋找經驗規律的預設。

J1 和 J2 講探究的方向和它要求的預設。另一推導 A5 取原文「缺少預設便失去線索」的意思。已要求有線索，否認預設就導致矛盾。[proveQ13_2](../lean/KantActivity.lean) 用經典反證法從這一步得到肯定的結論。

## 鑑賞判斷中要求贊同的根據

[§22，AA 5:239.20–33](https://www.korpora.org/Kant/aa05/239.html#z20) 說，主張某物美，要求別人應當贊同。至於別人實際會怎樣判斷，這句話並沒有預言。康德隨即把這個判斷當作共同感的一個例子，並加上條件，須能確定這個例子確實涵攝得當。

[§38](https://www.korpora.org/Kant/aa05/289.html#z30) 從純粹鑑賞判斷中對形式的愉悅談起。[第 290 頁注](https://www.korpora.org/Kant/aa05/290.html#1) 把感官感受或對象的概念當作規定根據的情形排除在純粹判斷之外。至於想像力和知性在眼前的表象中是否真有相應的協調，個案涵攝容易失誤（[第 291 頁](https://www.korpora.org/Kant/aa05/291.html#z01)）。[J4](../lean/KantActivity.lean#L267) 將純粹性與這次涵攝正確分列。兩項都成立，並且具有共同的主觀條件，便有資格要求普遍贊同。Claim 記這項資格。

[assentForced](Scope.lean#L98) 固定認識可傳達和 J3，由此已有共同條件。只改變哪些判斷獲得這項資格。在所有符合 J4 的安排中都必定獲得資格的，恰是純粹且涵攝正確的判斷。這裡的「恰是」要連同「所有安排」來讀。

[applicationCanFail](Scope.lean#L64) 給出兩次判斷，共同條件和純粹性都具備，只有一次涵攝正確。[assentNotCertificate](Scope.lean#L111) 先把資格限於成立的個案，再把誤用的一例也列入。兩種安排都滿足 J4 和 [Q14](Index.md#q14)。第二種安排是用來檢查箭頭能否倒轉的反例。若要憑資格本身推回某次涵攝正確，還得給出反向的依據。

## 組織體的部分和自然目的

鐘錶的輪子帶動另一個輪子，卻沒有因此把另一個輪子製造出來（[§65，AA 5:374.09–21](https://www.korpora.org/Kant/aa05/374.html#z09)）。[watchMotion](Scope.lean#L199) 讓每一零件的存在與形式都依整體設計而定，並讓兩個輪子間有運動傳遞。用這兩件事仍然交代不了一個部分怎樣參與另一部分的形成。鐘錶在這裡供比較，沒有把它列入有機自然產物。

[第 373 頁](https://www.korpora.org/Kant/aa05/373.html#z04) 先從部分與整體的關係說每一部分的存在和形式，接著說各部分在形式和聯結上彼此產生，憑自身的因果作用構成整體。就判斷者而言，整體的理念是認識這種系統統一性的根據。若讓一位製作者以這一理念從外部製造並聯結各部分，就回到了人工製品的說明。[第 375 頁](https://www.korpora.org/Kant/aa05/375.html#z17) 把自然目的用於引導反思和探究。

[Q15](Index.md#q15) 對每個產物各作一次推論。[J5](../lean/KantActivity.lean#L270) 從已列為有組織的產物取出兩項關係。欄名 `wholeDepends` 在此讀作各部分就其存在與形式有賴於同整體的關係，`reciprocal` 讀作各部分在形成和聯結上彼此產生。J6 由這兩項關係得出反思其內在可能性時須將它判作自然目的。康德在 §65 從自然目的說到所需的條件，也在 [5:375.26–376.07](https://www.korpora.org/Kant/aa05/375.html#z26) 由有組織的自然物說到這種判斷。J5、J6 是本文把後一推論展開的方式。

[roleOfJ5](Scope.lean#L140) 和 [roleOfJ6](Scope.lean#L151) 固定兩項關係。記 O 為列作有組織的產物，B 為兩項關係兼備的產物，N 為反思時須判作自然目的的產物。J5 寫作 O ⊆ B，J6 寫作 B ⊆ N，[Q15](Index.md#q15) 只說 O ⊆ N。若只知道 J6，N 最小可以就是 B。要保證這時 Q15 仍成立，恰好需要 J5。若只知道 J5，O 最大可以就是 B。要讓 Q15 對這樣的 O 也成立，恰好需要 J6。

原公式只在產物上量化。[Parts](Scope.lean#L169) 另給一種按部分檢查的讀法。每個部分都要有存在和形式兩項依賴。每個有序的相異部分對都要有形成和聯結兩方面的貢獻，容許經別的部分中介。這個讀法將「彼此」逐對展開，並未指定實際生成的途徑。三個部分 a、b、c 只用來逐項改變關係。

| 檢驗 | 第二件產物的情形 | 所見結果 |
| --- | --- | --- |
| [connectionGap](Scope.lean#L238) | 保留形成方面的全部貢獻，獨缺 c 對 a 的聯結貢獻 | 整體依賴仍在。J5 的第二項失效，保留 J6 仍可使 Q15 失敗。 |
| [dependenceGap](Scope.lean#L264) | c 的存在仍依賴整體，形式的依賴缺失 | 相互產生仍在。J5 的第一項失效，保留 J6 仍可使 Q15 失敗。 |
| [reflectiveStep](Scope.lean#L285) | 兩項關係都齊備，卻只把第一件判作自然目的 | J5 成立，J6 和 Q15 失敗。將判斷擴至兩項關係兼備者，Q15 隨即成立。 |

三次檢驗中第一件產物都具備兩項關係，且判作自然目的。程式每次都試把第二件也收入 O。前兩種情形正可看出，按 J5 應當把它排除。第三種情形則須修正 N 才能保留 J6。

## 從自然到自由

[導論第二節](https://www.korpora.org/Kant/aa05/176.html#z05)說，自由法則所規定的目的須能在感性世界實現。[第九節](https://www.korpora.org/Kant/aa05/195.html#z13)進一步指出，在我們的行動產生感性效果時，自然可以促進它，也能妨礙它。這些效果作為顯象仍在自然法則之下。到[第 196 頁第 1–11 行](https://www.korpora.org/Kant/aa05/196.html#z01)，康德在「自然」後面用括號指明作為感性存在者的人的自然。反思判斷力在尋求自然的特殊法則時，原已預設自然的合目的性，這一預設有它自己的根據。康德在這裡說明這個概念怎樣又能居間，使我們能設想終極目的的實現與自然法則相合。

談到目的時要留意三處的所指。[第八十三節](https://www.korpora.org/Kant/aa05/431.html#z23)把文化稱作自然就人類而言的最後目的。自然能做的，是使人具有自行設定目的、運用自然作手段的能力。[第八十四節](https://www.korpora.org/Kant/aa05/435.html#z15)談的是創造的終極目的，所指是作為道德存在者的人。[第八十七節](https://www.korpora.org/Kant/aa05/450.html#z04)說道德法則使我們有義務致力於世間由自由而可能的最高善。

[導論第九節第 196 頁](https://www.korpora.org/Kant/aa05/196.html#z12)的「eben demselben」回指同一基底。知性留下它未規定，判斷力使它具有可規定性，理性通過實踐法則規定它。康德接著說判斷力使過渡成為可能。[Q16](Index.md#q16) 把這一段逐案重建。Final 指向自由法則要求的終極目的，Concerns 表明探究關乎該目的在自然中實現的條件。它只記探究的對象，尚未判定實現是否可能。same 和 link 也以這一關係為前提。

[transitionRange](Scope.lean) 用兩個索引分別標記兩組讀法及探究，保留全部過渡前提。兩組各自成立，交換配對後沒有過渡。這個例子檢查逐案表示時量詞的範圍。原文用單數談終極目的，模型中的兩個索引沒有把兩個目的歸給康德。

[linkNeeded](TextTests.lean#L149) 保留同一基底、可規定性、實踐規定和這次探究與目的的關係，只移去 link。這時 Q16 可以失敗。第五節引入的保存條件另問，接受下一項要求時能否保有已滿足的要求。

## Reading the proofs

The argument for [Q13](Index.md#q13) concerns reflection on particular empirical laws. The alternative A5 takes up Kant’s explanation of why inquiry needs a guiding thread at [AA 5:185.13–22](https://www.korpora.org/Kant/aa05/185.html#z13).

In [§22](https://www.korpora.org/Kant/aa05/239.html#z20) the demand for agreement concerns what others ought to judge. [§38 and its note](https://www.korpora.org/Kant/aa05/290.html#1) give conditions for making that demand. The application of the principle can go wrong in a particular case. [Q14](Index.md#q14) represents purity and correct subsumption separately. With communicability and J3 fixed, [assentForced](Scope.lean#L98) identifies the judgments for which J4 guarantees a right to demand universal assent under every interpretation of Claim. They are exactly the pure judgments with correct subsumption. The quantifier over interpretations matters. [assentNotCertificate](Scope.lean#L111) extends the entitlement to a misapplied case while retaining a correctly subsumed example. J4 still holds. Its converse would rule out that extension.

In [§65](https://www.korpora.org/Kant/aa05/373.html#z04) the parts depend for their existence and form on their relation to the whole. They also produce one another in respect of form and combination. Kant calls the idea of the whole a ground for the judge’s cognition of systematic unity. He gives the concept of a natural end a [regulative use](https://www.korpora.org/Kant/aa05/375.html#z17) in reflection. The [wheel example](Scope.lean#L199) distinguishes transmitting motion from producing another part.

[Q15](Index.md#q15) quantifies over products. Let B comprise those meeting both conditions. [The premise J5](Scope.lean#L140) puts organized products inside B. [The premise J6](Scope.lean#L151) requires the judge to treat every product in B as a natural end. Holding B fixed, we can test J5 by giving the required judgment its smallest scope consistent with J6, namely B itself. To test J6, take B as the largest class of organized products consistent with J5. Each test gives an equivalence across interpretations. Q15 in a single interpretation need not imply either premise.

[Parts](Scope.lean#L169) adds a reading in which each distinct ordered pair of parts contributes to formation and connection, possibly through other parts. In [one test](Scope.lean#L238) c contributes to forming a but fails to help connect a to the whole. In [a second test](Scope.lean#L264) only the form of c loses its dependence on the whole. Each defeats one component of J5 while J6 holds. In [the last test](Scope.lean#L285) both products meet both conditions. Withholding the judgment from the second preserves J5 and defeats J6. A fully qualifying first product receives the judgment throughout.

In [Q16](Index.md#q16) an inquiry must concern the natural conditions for realizing the final end. The relation records the subject matter of the inquiry, leaving the possibility of realization to the argument. [transitionRange](Scope.lean#L76) distinguishes two interpretations of the final end and their associated inquiries. Each pair supports the transition, while exchanging partners fails. The two indices carry no implication that Kant recognizes two final ends.

Each [entry](Index.md) begins with a short German locator and links to the relevant pages of the Bonn Kant corpus. The AA line numbers refer to the printed text. Compare the distinction drawn in the passage with the domain, antecedent and conclusion of the formula. The proof column opens a Lean example built from the premise list. A successful derivation establishes sufficiency. A separate countermodel can establish the need for a premise relative to the other inputs held fixed.

For [Q06](Index.md#q06), §5 asks a conditional question before §7 supplies the practical starting point. The order of proof therefore differs from Kant’s exposition. In AA 5:28–29 read “sufficient” first as allowing the form and matter of a maxim each to suffice. The proof then requires an exclusion this reading fails to provide. The argument of §4 gives a reason to exclude matter as a ground of objective legislation. The remaining appeal to independence from sensible causation is explicit in [freedomByExclusion](TextTests.lean#L72). Compare the steps from freedom in the [second Critique](Index.md#q07k) with those in the [Groundwork](Index.md#q07g).

The tests in [TextTests.lean](TextTests.lean) also isolate the role of objective order in Q04, self-legislation in Q07 and the transition clause in Q16. For §7.3, an unrestricted predicate of desire may be chosen to coincide with validity. The restricted test instead fixes a particular predicate and compares settings for one agent. Holding need and ability constant is an interpretive condition on the settings. A dependence of validity on the stipulated predicate is stronger than failure of validity somewhere.

Run `python3 -B verify.py` from [studies/kant](../). The command checks all 23 derivations, the 13 supplementary results, the [13 scope checks](../verification/scope-tests.txt) and the paper’s own audit. It compares the generated pages with the source data offline. It does not download the German pages or judge translations. To change a reading, edit [passages.json](passages.json) and, if necessary, [ProofIndex.csv](../lean/ProofIndex.csv). Regenerate the index and examples with `python3 -B correspondence/build.py --write` and repeat the checks. The fragment after a page URL in the data stores a printed line span. Links with a line range open at its first numbered line.
