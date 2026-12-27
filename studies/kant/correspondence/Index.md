# Kant’s arguments in the three Critiques · 康德三大批判的論證

[Reading guide · 對讀方法](README.md) · [English preprint](../preprints/kant-unity-en.pdf) · [Lean examples](Routes.lean) · [Scope](Scope.lean) · [Countermodels](TextTests.lean)

The short German expressions help locate the passages in the Bonn Kant corpus. AA numbers give volume, page and, where indicated, printed lines. The formulas and interpretive notes are reconstructions. Each premise links to its definition. The last two links in each entry distinguish a check with the listed assumptions from the paper’s proof.

短引供定位。AA 標示學院版卷、頁及所選行號，A、B 為《純粹理性批判》兩版頁碼。下列公式與兩種語言的說明均屬重構。點前提代號可查定義，點「按表推導」可看只用該列前提的證明。同一命題的兩條自律論證分列。第三類比在二十一項以外。

R denotes reflection. Laws restricts it to the particular empirical laws of nature. These conditions form lawReflection in Lean. Final designates the final end prescribed by freedom. Concerns relates an inquiry to the conditions for realizing that end. Correct records correct subsumption in this case.

R 表示反思，Laws 將問題限定於自然的特殊經驗規律，兩者合為 Lean 的 lawReflection。Final 表示自由法則所規定的終極目的，Concerns 表示這次探究涉及其實現條件，Correct 表示此例涵攝正確。

[Q01](#q01) · [Q02](#q02) · [Q17](#q17) · [Q03](#q03) · [Q18](#q18) · [Q19](#q19) · [Q04](#q04) · [Q05](#q05) · [Q06](#q06) · [Q07K](#q07k) · [Q07G](#q07g) · [Q11](#q11) · [Q12](#q12) · [Q21](#q21) · [Q08](#q08) · [Q09](#q09) · [Q10](#q10) · [Q13](#q13) · [Q14](#q14) · [Q20](#q20) · [Q15](#q15) · [Q16](#q16)

## Q01

**Sensible conditions of cognition · 理論認識的感性條件** · A50–51/B74–76 · B146–148 · A34/B50–51 · Paper §2

“ein Gegenstand gegeben” · [AA 3:60.13–27](https://www.korpora.org/Kant/aa03/060.html#z13) · [AA 3:74.09–18](https://www.korpora.org/Kant/aa03/074.html#z09) · [AA 3:75.05–23](https://www.korpora.org/Kant/aa03/075.html#z05) · [AA 3:116.30–35](https://www.korpora.org/Kant/aa03/116.html#z30) · [AA 3:117.01–32](https://www.korpora.org/Kant/aa03/117.html#z01)

§22 區分思維一個對象和認識一個對象。就認識而言，對象須能在直觀中給予，並由概念來思維。A1 合寫這兩項。T1 依 §22 將認識的對象限於現實事物。數學對純直觀的規定在這裡另有其用。

Section 22 distinguishes thinking an object from cognizing it. A1 joins the thought of the object through a concept to the intuition in which it can be given. T1 takes the restriction in §22 to apply to cognition of real things. The mathematical determination of a pure intuition has a different scope.

`∀x [Know(x) → Think(x) ∧ E(x) ∧ Time(x)]`

**命題回譯**　就主体所认识的每一对象而言，主体思维它，它是可能经验的对象，并且处在时间中。

**適用範圍**　Know 取对现实事物的理论认识。三个必要条件合在一起，也没有给出认识的充分条件。

[`A1`](../lean/KantActivity.lean#L130) + [`T1`](../lean/KantActivity.lean#L147) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153)

[按表推導 · Listed inputs](Routes.lean#L11) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q02

**Forms of outer appearances · 外部顯象的時空形式** · A23/B38 · A34/B50–51 · Paper §2

“mittelbar” · [AA 3:52.20–29](https://www.korpora.org/Kant/aa03/052.html#z20) · [AA 3:60.13–27](https://www.korpora.org/Kant/aa03/060.html#z13)

要把兩種感覺表象為分處不同地點，已須有空間表象。這是 T4、T5 所說的空間條件。表象外物時，表象本身也是心靈的一種狀態。內感官的時間形式因而還間接地制約著外部顯象。T3 明列了時間條件。

Representing sensations as located apart already presupposes space. Time applies to outer appearances by a further consideration. A representation of something outside us is itself a state of the mind, subject to the form of inner sense. T4 and T5 give the spatial argument and T3 the temporal one.

`∀x [Out(x) → Time(x) ∧ Sp(x)]`

**命題回譯**　凡呈现给主体的外部显象，既在时间中，又在空间中。

**適用範圍**　内感官所受的时间条件也适用于外物的表象。由此无法把空间条件推及一切内感受。

[`T4`](../lean/KantActivity.lean#L156) + [`T5`](../lean/KantActivity.lean#L159) + [`T3`](../lean/KantActivity.lean#L153)

[按表推導 · Listed inputs](Routes.lean#L20) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q17

**Transcendental ideality · 時空的先驗觀念性** · A26–28/B42–44 · A32–36/B49–53 · Paper §2

“absolute Realität” · [AA 3:55.02–11](https://www.korpora.org/Kant/aa03/055.html#z02) · [AA 3:55.29–35](https://www.korpora.org/Kant/aa03/055.html#z29) · [AA 3:56.01–19](https://www.korpora.org/Kant/aa03/056.html#z01) · [AA 3:59.18–30](https://www.korpora.org/Kant/aa03/059.html#z18) · [AA 3:61.12–26](https://www.korpora.org/Kant/aa03/061.html#z12)

康德把空間命題的普遍效力限於能在我們外感官中顯現的對象。談時間時，他也把時間對感官一切對象的客觀效力，同它離開感性條件仍附於物自身的主張分開。I2 記下對轉用的限制。Q17 只取這一步，關於空間與時間的先驗觀念性，須合讀兩段的論證。

Kant limits the universal validity of spatial claims to objects that can appear to our outer sense. Time likewise holds for all objects given to our senses. This leaves no basis for attributing time to things apart from the form of our intuition. I2 records this restriction on transfer. Q17 takes only that step in the arguments for the transcendental ideality of space and time.

`∀z [ST(z) → Limit(z)]`

**命題回譯**　凡属人的时空直观形式，其适用都限于显象。

**適用範圍**　Limit 限制把这种形式转用于物自身的推论。它仍然容许对显象的普遍有效性。

[`I1`](../lean/KantActivity.lean#L285) + [`I2`](../lean/KantActivity.lean#L288)

[按表推導 · Listed inputs](Routes.lean#L28) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q03

**Applicability of a category to an object of experience · 經驗對象適用某一範疇** · B136–137 · B143 · B159–163 · Paper §2

“Functionen zu urtheilen” · [AA 3:111.04–15](https://www.korpora.org/Kant/aa03/111.html#z04) · [AA 3:115.05–18](https://www.korpora.org/Kant/aa03/115.html#z05) · [AA 3:124.11–35](https://www.korpora.org/Kant/aa03/124.html#z11) · [AA 3:125.01–15](https://www.korpora.org/Kant/aa03/125.html#z01) · [AA 3:125.17–24](https://www.korpora.org/Kant/aa03/125.html#z17) · [AA 3:126.01–18](https://www.korpora.org/Kant/aa03/126.html#z01) · [AA 3:127.10–30](https://www.korpora.org/Kant/aa03/127.html#z10)

§26 要把 §20 的論證落到人的時空直觀。勾勒房屋的形狀須合於空間統一，康德指出其中起作用的是量的範疇。觀看水結冰時，他轉到原因。deduction 保留判斷機能 f 與範疇 k(f) 的對應。Q03 弱化為某一範疇適用，兩例所需的具體範疇由文本指明。

Section 26 applies §20 to our forms of intuition. Tracing the shape of a house brings the manifold under quantity. Observing water freeze brings its succession under causality. The lemma deduction keeps the judging function f and its category k(f). Q03 retains only existence, leaving identification of the particular category to the passage.

`∀x [E(x) → ∃c K(c,x)]`

**命題回譯**　对每个可能经验的对象，至少有一个范畴适用于它。

**適用範圍**　对象先于范畴量化。指定哪个范畴适用，还要看相应判断机能。

[`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`D3`](../lean/KantActivity.lean#L168) + [`D4`](../lean/KantActivity.lean#L171)

[按表推導 · Listed inputs](Routes.lean#L35) · [`Critiques.category`](../lean/Critiques.lean#L61)

## Q18

**Conditions of possible experience · 經驗條件的先天效力** · B19 · A158/B197 · Paper §2

“objective Gültigkeit” · [AA 3:39.27–29](https://www.korpora.org/Kant/aa03/039.html#z27) · [AA 3:145.21–28](https://www.korpora.org/Kant/aa03/145.html#z21) · [AA 3:145.30–37](https://www.korpora.org/Kant/aa03/145.html#z30) · [AA 3:146.26–33](https://www.korpora.org/Kant/aa03/146.html#z26)

再版導論以「先天綜合判斷如何可能」提出純粹理性的總問題。至 A158/B197，康德把直觀的形式、想像力的綜合和統覺的統一聯繫到可能經驗。經驗之所以可能的條件也就是經驗對象之所以可能的條件，先天綜合判斷由此取得對這些對象的客觀效力。S1 取前一層條件，S2 限定效力所及的對象。

The second edition’s Introduction asks how synthetic judgments a priori are possible. At A158/B197 Kant relates the forms of intuition, the synthesis of imagination and the unity of apperception to possible experience. The conditions of the possibility of experience also condition the objects of experience. Synthetic judgments a priori thus have objective validity for those objects. S1 records the transfer of conditions and S2 the scope of validity.

`∀p [Need(p) → Valid(p)]`

**命題回譯**　凡为经验综合所必需的原则，都对经验对象先天有效。

**適用範圍**　必要性是前提。哪些原则符合这一前提，须分别考察。

[`S1`](../lean/KantActivity.lean#L291) + [`S2`](../lean/KantActivity.lean#L294)

[按表推導 · Listed inputs](Routes.lean#L45) · [`Critiques.objectiveValidity`](../lean/Critiques.lean#L68)

## Q19

**What persists through alteration · 變化中的持存者** · A182–184/B224–227 · B232–233 · Paper §2

“beharrt die Substanz” · [AA 3:162.04–26](https://www.korpora.org/Kant/aa03/162.html#z04) · [AA 3:163.22–32](https://www.korpora.org/Kant/aa03/163.html#z22) · [AA 3:165.27–37](https://www.korpora.org/Kant/aa03/165.html#z27) · [AA 3:166.01–07](https://www.korpora.org/Kant/aa03/166.html#z01) · [AA 3:166.16–28](https://www.korpora.org/Kant/aa03/166.html#z16)

要知覺一物改變，兩個相繼的規定須屬於某個仍然存在的東西。時間本身無法被知覺，reference 因而在顯象中尋找持存的參照。identify 把它判作實體。Q19 只處理變化的承擔者，第一類比還論及實體量的守恆。

Perceiving an alteration requires successive determinations of something that endures. Since time itself cannot be perceived, reference requires a persisting correlate in appearance. The step identify treats it as substance. Q19 covers the bearer of change. The First Analogy also addresses conservation of the quantity of substance.

`∀x [Ch(x) → Sub(x)]`

**命題回譯**　对每个经验中的变化，须有持存的实体作为变化的承担者。

**適用範圍**　Sub 将对持存者的要求记作关于该变化的谓词。式中没有另行量化实体或说明如何认出它。

[`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153) + [`C1`](../lean/KantActivity.lean#L174) + [`TimeLinks.objChange`](../lean/KantTree.lean#L203) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.reference`](../lean/KantTree.lean#L205) + [`TimeLinks.persist`](../lean/KantTree.lean#L206) + [`D4`](../lean/KantActivity.lean#L171) + [`TimeLinks.identify`](../lean/KantTree.lean#L207)

[按表推導 · Listed inputs](Routes.lean#L52) · [`Critiques.persistence`](../lean/Critiques.lean#L76)

## Q04

**Causality and succession · 因果律與客觀相繼** · B162–163 · A189–195/B234–240 · Paper §2

“nach einer Regel” · [AA 3:126.01–18](https://www.korpora.org/Kant/aa03/126.html#z01) · [AA 3:166.01–07](https://www.korpora.org/Kant/aa03/166.html#z01) · [AA 3:166.29–33](https://www.korpora.org/Kant/aa03/166.html#z29) · [AA 3:167.14–34](https://www.korpora.org/Kant/aa03/167.html#z14) · [AA 3:168.01–07](https://www.korpora.org/Kant/aa03/168.html#z01) · [AA 3:168.25–35](https://www.korpora.org/Kant/aa03/168.html#z25) · [AA 3:169.01–37](https://www.korpora.org/Kant/aa03/169.html#z01) · [AA 3:170.01–37](https://www.korpora.org/Kant/aa03/170.html#z01) · [AA 3:171.01–24](https://www.korpora.org/Kant/aa03/171.html#z01)

觀看房屋時可以先看屋頂也可以先看地基。若船正順流而下，對它這次運動的把握就有規定的先後。兩例都有知覺相繼，問題在於後一狀態如何由先行條件取得確定的位置。order 把這個要求落到依規則的相繼，cause 和 causal 才指出相應的範疇。

One may inspect the roof first or begin below. The same passage of the ship downstream imposes an order on apprehension. Since perceptions succeed one another in both cases, Kant must explain what fixes the position of the later state. The premise order supplies succession by a rule. The premises cause and causal identify the category.

`∀x [Ch(x) → Caus(x)]`

**命題回譯**　每一个变化都服从因果规则。

**適用範圍**　变化指经验中有客观次序的变化。先后看到两样东西，尚未给出这一前提。

[`Q19`](../lean/KantActivity.lean#L366) + [`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153) + [`C1`](../lean/KantActivity.lean#L174) + [`TimeLinks.objChange`](../lean/KantTree.lean#L203) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.bearer`](../lean/KantTree.lean#L208) + [`TimeLinks.order`](../lean/KantTree.lean#L209) + [`TimeLinks.cause`](../lean/KantTree.lean#L210) + [`D4`](../lean/KantActivity.lean#L171) + [`TimeLinks.causal`](../lean/KantTree.lean#L211)

[按表推導 · Listed inputs](Routes.lean#L75) · [`Critiques.succession`](../lean/Critiques.lean#L85)

## III. Analogie

**Simultaneity · 同時性** · A211–213/B256–259 · Paper §2

“am Monde” · [AA 4:141.10–22](https://www.korpora.org/Kant/aa04/141.html#z10) · [AA 3:180.21–26](https://www.korpora.org/Kant/aa03/180.html#z21) · [AA 3:180.28–30](https://www.korpora.org/Kant/aa03/180.html#z28) · [AA 3:181.01–37](https://www.korpora.org/Kant/aa03/181.html#z01) · [AA 3:182.01–26](https://www.korpora.org/Kant/aa03/182.html#z01)

初版從 A 經 B、C、D 到 E，再從 E 回到 A，說明把握共在者時先後次序可以互換。再版原理限定在能於空間中被知覺為共在的實體，證明才舉月球和地球。為使兩次相繼的觀看給出對象在同一時間裡的位置，康德要求彼此能為對方的規定提供根據。interact 採納這一步。community 保留直接或間接的交互作用。

In the first edition one can go from A through B, C and D to E and also from E to A. The second edition restricts the principle to substances that can be perceived as simultaneous in space. Its proof introduces the moon and the earth. For successive perceptions to locate the objects in one and the same time, Kant requires each substance to ground determinations of the other. The reconstruction adopts this step in interact. The field community retains both direct and mediated interaction.

`∀x [Together(x) → Reciprocal(x)]`

**命題回譯**　凡被經驗為同時存在的情形，都須有相互作用。

**適用範圍**　這是另列的第三類比。先後知覺兩物尚未給出同時存在的判斷。

[`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153) + [`TimeLinks.coexists`](../lean/KantTree.lean#L212) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.interact`](../lean/KantTree.lean#L213) + [`D4`](../lean/KantActivity.lean#L171) + [`TimeLinks.community`](../lean/KantTree.lean#L214)

[按表推導 · Listed inputs](Routes.lean#L100) · [`Critiques.simultaneity`](../lean/Critiques.lean#L95)

## Q05

**Regress in the series of conditions · 條件系列的回溯** · A307/B364 · A508–509/B536–537 · A512–514 · Paper §2

“regulatives Princip” · [AA 3:242.26–35](https://www.korpora.org/Kant/aa03/242.html#z26) · [AA 3:243.01–08](https://www.korpora.org/Kant/aa03/243.html#z01) · [AA 3:348.25–34](https://www.korpora.org/Kant/aa03/348.html#z25) · [AA 3:349.01–30](https://www.korpora.org/Kant/aa03/349.html#z01) · [AA 3:351.04–37](https://www.korpora.org/Kant/aa03/351.html#z04) · [AA 3:352.01–07](https://www.korpora.org/Kant/aa03/352.html#z01)

理性要求尋求條件的完全性。到了二律背反的解決，康德還要判定這項要求如何指導顯象系列的回溯。已給定一個人，追溯其祖先與分割直觀中給定的整體，回溯方式有別。A3、R1 只取經驗系列中不得任意停在絕對無條件者這一規則。

Reason seeks completeness of conditions. In resolving the antinomy Kant asks how this demand directs the regress among appearances. Tracing the ancestry of a given person differs from dividing a whole given in intuition. A3 and R1 retain their common prescription for empirical series, to continue the inquiry without positing an absolutely unconditioned stopping point.

`∀b [(Cond(b) ∧ EmpiricalSeries(b)) → Next(b)]`

**命題回譯**　对每个已给定的有条件者，若其条件属于经验系列，就应继续追索条件。

**適用範圍**　Next 表示继续追索的要求。式中没有给出一个完成的条件总体。

[`A3`](../lean/KantActivity.lean#L136) + [`R1`](../lean/KantActivity.lean#L183)

[按表推導 · Listed inputs](Routes.lean#L120) · [`Critiques.regress`](../lean/Critiques.lean#L102)

## Q06

**Practical reality of freedom · 自由的實踐實在性** · KpV §§5–7 · Paper §3

“Factum der Vernunft” · [AA 5:4](https://www.korpora.org/Kant/aa05/004.html) · [AA 5:28.29–38](https://www.korpora.org/Kant/aa05/028.html#z29) · [AA 5:29.01–09](https://www.korpora.org/Kant/aa05/029.html#z01) · [AA 5:29.23–35](https://www.korpora.org/Kant/aa05/029.html#z23) · [AA 5:30.01–09](https://www.korpora.org/Kant/aa05/030.html#z01) · [AA 5:30.22–39](https://www.korpora.org/Kant/aa05/030.html#z22) · [AA 5:31.07–13](https://www.korpora.org/Kant/aa05/031.html#z07) · [AA 5:31.24–37](https://www.korpora.org/Kant/aa05/031.html#z24) · [AA 5:47.21–30](https://www.korpora.org/Kant/aa05/047.html#z21) · [註 · AA 5:4](https://www.korpora.org/Kant/aa05/004.html#1)

§5 假定單憑立法形式就能規定意志，問這個意志具有何種性質。§6 的附註改問我們從何處認識自由。受威脅的證人承認自己能拒絕作偽證，仍未敢預告自己的行動。§7 才稱根本法則的意識為理性的事實。P0、P1 取後一條認識進路，P2 回用 §5。

Section 5 asks what a will must be like given determination by legislative form alone. The remark to §6 asks how we become aware of freedom. The witness concedes that he can refuse false testimony while hesitating to predict his action. Section 7 names consciousness of the law a fact of reason. P0 and P1 take that epistemic starting point and P2 returns to §5.

`Free`

**命題回譯**　主体具有自由。

**適用範圍**　这是证明的目标。由法则意识认识自由的步骤在 P0 至 P2 中。承认自己能够拒绝作伪证，仍容许实际屈从。

[`P0`](../lean/KantActivity.lean#L186) + [`P1`](../lean/KantActivity.lean#L189) + [`P2`](../lean/KantActivity.lean#L192)

[按表推導 · Listed inputs](Routes.lean#L127) · [`Critiques.freedom`](../lean/Critiques.lean#L143)

## Q07K

**Autonomy and universal legislation · 自律與普遍立法** · KpV §§4, 6–8 · Paper §3

“dennoch bestimmbar” · [AA 5:27.01–19](https://www.korpora.org/Kant/aa05/027.html#z01) · [AA 5:29.10–22](https://www.korpora.org/Kant/aa05/029.html#z10) · [AA 5:30.36–39](https://www.korpora.org/Kant/aa05/030.html#z36) · [AA 5:33.06–21](https://www.korpora.org/Kant/aa05/033.html#z06) · [AA 5:34.11–29](https://www.korpora.org/Kant/aa05/034.html#z11)

§6 給定自由意志，求唯一能必然規定它的法則。F3 說，自由意志不以經驗所給的質料為規定根據，仍須能受法則規定。法則所含只有質料和立法形式，F4 因而只留下準則中的立法形式。§8 把這種規定說成純粹實踐理性自己的立法，這一步列為 F5。P3 由自律引出 §7 所述的普遍立法要求。

Section 6 takes a free will as given. F3 excludes the empirical matter of the law as its determining ground while retaining determinability by law. Since the law contains only matter and legislative form, F4 leaves the legislative form of the maxim as the sole ground. F5 takes up the account of positive freedom as pure practical reason’s own legislation in §8. P3 draws from autonomy the requirement of universal legislation stated in §7.

`Aut ∧ Test`

**命題回譯**　主体的意志自律，行动所依的准则须能同时作为普遍立法的原则。

**適用範圍**　两条推导都先给定自由。《奠基》从自由因果性推到自己立法。第二批判考察意志仍能受法则规定时，何者能作规定根据。NoMatter 排除以经验质料为根据，意愿仍有对象。Test 表示对准则的一般要求，公式未对任何特定准则作检验。

[`Q06`](../lean/KantActivity.lean#L327) + [`F3`](../lean/KantActivity.lean#L201) + [`F4`](../lean/KantActivity.lean#L204) + [`F5`](../lean/KantActivity.lean#L207) + [`P3`](../lean/KantActivity.lean#L210)

[按表推導 · Listed inputs](Routes.lean#L135) · [`Critiques.autonomyKpV`](../lean/Critiques.lean#L147)

## Q07G

**Autonomy and universal legislation · 自律與普遍立法** · GMS III · Paper §3

“sich selbst ein Gesetz” · [AA 4:446.07–24](https://www.korpora.org/Kant/aa04/446.html#z07) · [AA 4:447.01–14](https://www.korpora.org/Kant/aa04/447.html#z01) · [AA 4:447.26–35](https://www.korpora.org/Kant/aa04/447.html#z26) · [AA 4:448.01–22](https://www.korpora.org/Kant/aa04/448.html#z01)

《奠基》第三章把意志理解為理性生物的一種因果性。F1 取自由的因果性仍服從法則、且能不受外來原因規定而起作用。F2 採用康德從這兩點到意志自己給自己立法的推論。P3 進而限制可據以行動的準則。這裡暫依 Q06 假定自由。到 AA 4:448，康德另論有意志的理性存在者須在自由的理念下行動。

Part III treats the will as a kind of causality belonging to rational living beings. F1 takes free causality to be lawful and capable of acting independently of determination by alien causes. F2 takes Kant’s inference to the will’s giving itself its own law. P3 states the resulting restriction on maxims. Q06 supplies the assumption of freedom here. At 4:448 Kant turns to acting under the idea of freedom.

`Aut ∧ Test`

**命題回譯**　主体的意志自律，行动所依的准则须能同时作为普遍立法的原则。

**適用範圍**　两条推导都先给定自由。《奠基》从自由因果性推到自己立法。第二批判考察意志仍能受法则规定时，何者能作规定根据。NoMatter 排除以经验质料为根据，意愿仍有对象。Test 表示对准则的一般要求，公式未对任何特定准则作检验。

[`Q06`](../lean/KantActivity.lean#L327) + [`F1`](../lean/KantActivity.lean#L195) + [`F2`](../lean/KantActivity.lean#L198) + [`P3`](../lean/KantActivity.lean#L210)

[按表推導 · Listed inputs](Routes.lean#L149) · [`Critiques.autonomy`](../lean/Critiques.lean#L154)

## Q11

**Duty to promote the highest good · 促進最高善的義務** · KpV Dialectic II · RGV Preface · Paper §3

“das ganze Object” · [AA 5:109.17–37](https://www.korpora.org/Kant/aa05/109.html#z17) · [AA 5:110.01–35](https://www.korpora.org/Kant/aa05/110.html#z01) · [AA 5:111.01–05](https://www.korpora.org/Kant/aa05/111.html#z01) · [AA 5:114.02–09](https://www.korpora.org/Kant/aa05/114.html#z02) · [AA 5:119.11–23](https://www.korpora.org/Kant/aa05/119.html#z11) · [AA 6:4.11–26](https://www.korpora.org/Kant/aa06/004.html#z11) · [AA 6:5.01–37](https://www.korpora.org/Kant/aa06/005.html#z01) · [AA 6:6](https://www.korpora.org/Kant/aa06/006.html) · [註 · AA 6:6–7](https://www.korpora.org/Kant/aa06/006.html#1)

法則既已規定意志，人還須如何看待行動的結果？《宗教》序言說明人何以需要為行動設想一個終極目的。第二批判把德性及與德性相稱的幸福合為完滿的善。G1 取兩處合讀所得的綜合命題，要求人促進這個整體。

Once the law has determined the will, what concern can agents have for the outcome? The preface to Religion explains the human need to conceive a final end. The second Critique joins virtue and happiness proportioned to it in the complete good. G1 takes the duty to promote this whole as a synthetic premise drawn from the two passages.

`Fin → Duty`

**命題回譯**　如果主体是依目的行动的有限者，就有义务促进最高善。

**適用範圍**　G1 把普遍立法的要求同促进最高善联系起来。促进的义务本身尚未给出最高善可实现的前提。

[`Q07`](../lean/KantActivity.lean#L330) + [`G1`](../lean/KantActivity.lean#L237)

[按表推導 · Listed inputs](Routes.lean#L161) · [`Critiques.highestGood`](../lean/Critiques.lean#L160)

## Q12

**Practical postulates of immortality and God · 靈魂不朽與上帝存在的實踐懸設** · KpV Dialectic II, IV–V · Paper §3

“Unsterblichkeit der Seele” · [AA 5:119.11–23](https://www.korpora.org/Kant/aa05/119.html#z11) · [AA 5:122.04–25](https://www.korpora.org/Kant/aa05/122.html#z04) · [AA 5:124.04–35](https://www.korpora.org/Kant/aa05/124.html#z04) · [AA 5:125.01–37](https://www.korpora.org/Kant/aa05/125.html#z01) · [AA 5:126.01–13](https://www.korpora.org/Kant/aa05/126.html#z01) · [AA 5:132.09–29](https://www.korpora.org/Kant/aa05/132.html#z09)

在 AA 5:125 的括號裡，康德從應當促進最高善轉到預設最高善本身可能。G2 保留這一轉折。完全相合要求無盡進展及同一人格的延續。德福相稱則要求設想具有知性與意志的自然創始者。義務所指向的是促進最高善，上帝存在在此是實踐理性的需要。AA 5:132 另列自由。

The parenthesis at 5:125 moves from a duty to promote the highest good to the presupposition that this good is possible. G2 registers that move. Complete conformity calls for endless progress of the same person. Proportionate happiness calls for an intelligent cause of nature endowed with will. The duty concerns promotion of the good. Belief in God answers a practical need. The list at 5:132 also includes freedom.

`Fin → Imm ∧ God`

**命題回譯**　如果主体是依目的行动的有限者，就须在实践上悬设灵魂不朽和上帝存在。

**適用範圍**　两项悬设分别涉及无尽的道德进展和德福相称。由促进的义务到对象的可能性另用了 G2。

[`Q11`](../lean/KantActivity.lean#L342) + [`G2`](../lean/KantActivity.lean#L240) + [`G3`](../lean/KantActivity.lean#L243) + [`G4`](../lean/KantActivity.lean#L246) + [`G5`](../lean/KantActivity.lean#L249) + [`G6`](../lean/KantActivity.lean#L252) + [`G7`](../lean/KantActivity.lean#L255)

[按表推導 · Listed inputs](Routes.lean#L168) · [`Critiques.postulates`](../lean/Critiques.lean#L174)

## Q21

**Duties as divine commands · 義務作為神的命令** · KpV Dialectic II · RGV IV, AA 6:153–154 n. · Paper §3

“göttlicher Gebote” · [AA 5:129.07–15](https://www.korpora.org/Kant/aa05/129.html#z07) · [AA 5:129.16–30](https://www.korpora.org/Kant/aa05/129.html#z16) · [AA 6:153.28–29](https://www.korpora.org/Kant/aa06/153.html#z28) · [AA 6:154.01–05](https://www.korpora.org/Kant/aa06/154.html#z01) · [註 · AA 6:153–154](https://www.korpora.org/Kant/aa06/153.html#1)

康德先交代道德法則如何藉最高善引向宗教，再說在宗教中如何理解義務。G8 在普遍立法的要求和對上帝的實踐懸設下，取承認本已成立的義務為神的命令這一步。AA 6:153–154 的註另說，在一般宗教中沒有直接對神負有的特殊義務。續註見電子版第 153 頁的換頁標記之後。

The moral law leads through the highest good to religion. Given the requirement of universal legislation and the practical postulate of God, G8 concerns recognition of antecedently binding duties as divine commands. A separate point in the note at 6:153–154 excludes a special class of duties directly owed to God in a universal religion. The continuation follows the page break on the digital page for 6:153.

`Fin → Divine`

**命題回譯**　如果主体是依目的行动的有限者，就应将自身的义务视为神的命令。

**適用範圍**　G8 说明如何理解已经成立的义务。AA 6:153–154 注另说一般宗教中没有直接对神负有的特殊义务，这一点未在 G8 中另行证明。

[`Q07`](../lean/KantActivity.lean#L330) + [`Q11`](../lean/KantActivity.lean#L342) + [`G2`](../lean/KantActivity.lean#L240) + [`G3`](../lean/KantActivity.lean#L243) + [`G6`](../lean/KantActivity.lean#L252) + [`G7`](../lean/KantActivity.lean#L255) + [`G8`](../lean/KantActivity.lean#L309)

[按表推導 · Listed inputs](Routes.lean#L183) · [`Critiques.religion`](../lean/Critiques.lean#L181)

## Q08

**Humanity as an end in itself · 人性作為目的自身** · GMS II · Paper §3

“niemals bloß als Mittel” · [AA 4:428.03–37](https://www.korpora.org/Kant/aa04/428.html#z03) · [AA 4:429.01–12](https://www.korpora.org/Kant/aa04/429.html#z01) · [AA 4:430.10–27](https://www.korpora.org/Kant/aa04/430.html#z10) · [註 · AA 4:429](https://www.korpora.org/Kant/aa04/429.html#1)

康德先說，人必然把自己的存在表象為目的自身。接著他把每個其他理性存在者的表象歸於同一理性根據，並在註中稱之為懸設。H1 取這項共同根據，H2 將它與普遍立法的要求合用，推出客觀目的。H3 由此限制對自己和別人的使用。AA 4:430 又論及培養自己的能力和促進他人的目的。

Kant first says that a human being necessarily represents his or her own existence as an end in itself. He attributes this representation to every other rational being on the same rational ground, marking the claim as a postulate in a note. H1 takes this common ground. H2 combines it with the demand of universal legislation to infer an objective end. H3 constrains the use of humanity in oneself and in others. At 4:430 Kant goes on to cultivating one’s powers and promoting the ends of others.

`∀y [(y = s ∨ Other(y)) → Respect(y)]`

**命題回譯**　主体对自己和每一位其他理性者，都须同时把其人性当作目的自身。

**適用範圍**　H1 取同一理性根据。H2 另用普遍立法的要求。H3 限制仅用作手段的做法。各项具体义务还须分别考察。

[`Q07`](../lean/KantActivity.lean#L330) + [`H1`](../lean/KantActivity.lean#L213) + [`H2`](../lean/KantActivity.lean#L216) + [`H3`](../lean/KantActivity.lean#L219)

[按表推導 · Listed inputs](Routes.lean#L195) · [`Critiques.humanity`](../lean/Critiques.lean#L216)

## Q09

**Right and coercion · 法權與強制權能** · MS, Rechtslehre §§C–E · Paper §3

“Hindernisses der Freiheit” · [AA 6:230.27–34](https://www.korpora.org/Kant/aa06/230.html#z27) · [AA 6:231.01–02](https://www.korpora.org/Kant/aa06/231.html#z01) · [AA 6:231.22–34](https://www.korpora.org/Kant/aa06/231.html#z22) · [AA 6:232.16–29](https://www.korpora.org/Kant/aa06/232.html#z16)

康德先從外在自由能否依普遍法則共存來說明法權。當某種自由的運用本身妨礙這樣的自由，抵抗它的強制就阻止了這項妨礙。L1 指明受抵抗的是什麼，L2、L3 由此說明強制在這一關係上合乎法權。

Kant relates right to the coexistence of external freedom under universal laws. When a use of freedom itself obstructs such freedom, coercion opposing that use hinders the obstruction. L1 identifies what the coercion opposes. L2 and L3 connect that opposition to the universal principle of right.

`∀a [Resist(a) → Right(a)]`

**命題回譯**　凡抵抗普遍法则下自由所受妨碍的强制，仅就它阻止该妨碍而言，合乎法权。

**適用範圍**　Resist 限定了抵抗的对象。判定一项具体强制是否抵抗了这样的妨碍，须另给理由。

[`L1`](../lean/KantActivity.lean#L222) + [`L2`](../lean/KantActivity.lean#L225) + [`L3`](../lean/KantActivity.lean#L228)

[按表推導 · Listed inputs](Routes.lean#L204) · [`Critiques.right`](../lean/Critiques.lean#L220)

## Q10

**Duty to enter a civil condition · 進入公民狀態的義務** · MS, Rechtslehre §§42, 44 · Paper §3

“bürgerlichen Zustand” · [AA 6:307.07–13](https://www.korpora.org/Kant/aa06/307.html#z07) · [AA 6:312.01–21](https://www.korpora.org/Kant/aa06/312.html#z01) · [AA 6:312.22–33](https://www.korpora.org/Kant/aa06/312.html#z22)

即便當事人都善良且愛好公正，財產爭議仍可能沒有能作有效判決的法官。康德從各自片面決定權利的處境說明為何無法避免交往的人須共同進入公共法權狀態。L4 記裁決的缺位，L5 表達離開這種狀態的義務。

Even well-disposed parties who love justice may lack a judge competent to settle a disputed title. Kant starts from unilateral determinations of right among parties whose interaction is unavoidable. L4 records the lack of binding adjudication. L5 gives the obligation to enter a public legal condition together.

`∀v [Priv(v) → Civil(v)]`

**命題回譯**　在每个交往无法避免而权利仍由私人各自裁断的处境中，主体都应进入公民状态。

**適用範圍**　Civil 表示义务。主体实际会怎样行动，命题未作预测。

[`L4`](../lean/KantActivity.lean#L231) + [`L5`](../lean/KantActivity.lean#L234)

[按表推導 · Listed inputs](Routes.lean#L212) · [`Critiques.right`](../lean/Critiques.lean#L220)

## Q13

**Formal purposiveness of nature · 自然的形式合目的性** · KU Introduction IV–V · Paper §4

“weder der Natur ein Gesetz” · [AA 5:179.19–35](https://www.korpora.org/Kant/aa05/179.html#z19) · [AA 5:180.01–30](https://www.korpora.org/Kant/aa05/180.html#z01) · [AA 5:183.05–37](https://www.korpora.org/Kant/aa05/183.html#z05) · [AA 5:184.01–10](https://www.korpora.org/Kant/aa05/184.html#z01) · [AA 5:185.13–22](https://www.korpora.org/Kant/aa05/185.html#z13) · [AA 5:185.23–37](https://www.korpora.org/Kant/aa05/185.html#z23) · [AA 5:186.01–21](https://www.korpora.org/Kant/aa05/186.html#z01)

知道每一變化都有原因，仍未規定自然中的各種原因究竟按哪些經驗規律發生作用。這些規律可以紛繁到人無從歸類。J1 在只給出特殊者時要求尋求普遍者。J2 把規律間有可供人認識的秩序列為尋求這項聯繫的預設。A5 另從探究所需的線索重建 AA 5:185 的理由。判斷力將這條法則給自己的反思。

Knowing that every alteration has a cause leaves open the particular empirical laws under which causes operate. The laws could be too diverse for us to classify. J1 requires a search for higher principles when only the particular is given. J2 presupposes order accessible to us as a condition of that search. A5 reconstructs the role of the guiding thread at 5:185. Judgment gives the law to its own reflection.

`∀l [(R(l) ∧ Laws(l)) → Z(l)]`

**命題回譯**　凡主体对自然的特殊经验规律作反思的探究，都须预设自然的形式合目的性。

**適用範圍**　两个条件共同限定探究的范围。这里提出反思所需的预设，尚未断言自然本身出于设计。

[`J1`](../lean/KantActivity.lean#L258) + [`J2`](../lean/KantActivity.lean#L261)

[按表推導 · Listed inputs](Routes.lean#L219) · [`Critiques.purposiveness`](../lean/Critiques.lean#L247)

## Q14

**Entitlement to demand assent · 要求他人贊同的資格** · KU §§21–22, 38 · Paper §4

“subjectiven Bedingungen” · [AA 5:238.17–36](https://www.korpora.org/Kant/aa05/238.html#z17) · [AA 5:239.01–10](https://www.korpora.org/Kant/aa05/239.html#z01) · [AA 5:239.11–33](https://www.korpora.org/Kant/aa05/239.html#z11) · [AA 5:289.30–34](https://www.korpora.org/Kant/aa05/289.html#z30) · [AA 5:290.01–24](https://www.korpora.org/Kant/aa05/290.html#z01) · [AA 5:291.01–13](https://www.korpora.org/Kant/aa05/291.html#z01) · [註 · AA 5:290](https://www.korpora.org/Kant/aa05/290.html#1)

§21 從認識的可傳達性回溯諸能力的共同條件。§22 說的是別人應當贊同，並未預言他們實際會贊同。§38 及其附註保留個案涵攝出錯的可能。J3 取第一步。J4 在這些共同條件下，對純粹鑑賞判斷另給出此例涵攝正確的前提，由此推出要求普遍贊同的資格。

Section 21 traces the communicability of cognition back to shared subjective conditions. Section 22 speaks of the assent others ought to give and leaves their actual response open. Section 38 and its note allow error in subsumption. J3 takes the first step. Given the shared conditions, J4 infers entitlement to demand universal assent for a pure judgment of taste if the subsumption in this case is correct.

`∀t [Taste(t) ∧ Correct(t) ∧ Comm → Claim(t)]`

**命題回譯**　对每个纯粹鉴赏判断，若这个个案涵摄正确且认识能普遍传达，主体就有资格要求普遍赞同。

**適用範圍**　J3 从可传达性引出共同的主观条件。J4 用到这个判断的正确涵摄。要求赞同的资格不保证人人事实上赞同。

[`J3`](../lean/KantActivity.lean#L264) + [`J4`](../lean/KantActivity.lean#L267)

[按表推導 · Listed inputs](Routes.lean#L226) · [`Critiques.taste`](../lean/Critiques.lean#L250)

## Q20

**Genius and fine art · 天才與美的藝術** · KU §§45–47 · Paper §4

“Naturgabe” · [AA 5:306.11–23](https://www.korpora.org/Kant/aa05/306.html#z11) · [AA 5:307.09–35](https://www.korpora.org/Kant/aa05/307.html#z09) · [AA 5:308.01–17](https://www.korpora.org/Kant/aa05/308.html#z01) · [AA 5:309.28–37](https://www.korpora.org/Kant/aa05/309.html#z28) · [AA 5:310.01–05](https://www.korpora.org/Kant/aa05/310.html#z01)

美的藝術作為藝術須有規則，單憑確定概念的規則卻不足以判定作品是美的。K1 把製作對規則的需要與缺少保證美的製作規程合寫。K2 取康德的推論，須由藝術家的自然稟賦給藝術以規則。§§46–47 還談到作品何以能作範例，以及後學如何據此檢驗自己的天賦。

Fine art as art requires a rule. A rule based on determinate concepts cannot by itself settle the beauty of the work. K1 combines the need for a rule in production with the absence of a recipe guaranteeing beauty. K2 takes Kant’s inference to the artist’s natural endowment as giving the rule to art. Sections 46–47 also discuss the exemplary character of a work and how successors test their own gifts against it.

`∀h [Art(h) → Genius(h)]`

**命題回譯**　每一件美的艺术作品，其制作都需要天才。

**適用範圍**　K2 从美的艺术需要规则又缺少保证美的制作规程，推到由天才给艺术以规则。作品的示范作用和后学如何学习，须另读 §§46–47。

[`K1`](../lean/KantActivity.lean#L303) + [`K2`](../lean/KantActivity.lean#L306)

[按表推導 · Listed inputs](Routes.lean#L233) · [`Critiques.genius`](../lean/Critiques.lean#L253)

## Q15

**Organisms and natural ends · 有機體與自然目的** · KU §§65–66 · Paper §4

“sich selbst organisirendes Wesen” · [AA 5:373.04–37](https://www.korpora.org/Kant/aa05/373.html#z04) · [AA 5:374.01–26](https://www.korpora.org/Kant/aa05/374.html#z01) · [AA 5:375.17–28](https://www.korpora.org/Kant/aa05/375.html#z17) · [AA 5:376.01–23](https://www.korpora.org/Kant/aa05/376.html#z01)

鐘錶的齒輪能傳遞運動，卻不能彼此製造。J5 從有機組織取出兩項。各部分就其存在和形式而言，只有通過它們與整體的關係才可能。各部分又在形式與結合上彼此產生。整體的理念給判斷者以認識這一系統統一性的根據。J6 要求在反思產物的內在可能性時把它判作自然目的。

The wheels of a watch transmit motion without producing each other. J5 draws two conditions from the organization of a natural product. The parts depend for their existence and form on their relation to the whole. They also produce one another in form and combination. The idea of the whole provides a ground for cognizing this systematic unity. J6 requires us to judge the product as a natural end in reflecting on its internal possibility.

`∀o [Org(o) → End(o)]`

**命題回譯**　对每一个有机组织的自然产物，主体在反思其内在可能性时，应当将它判断为自然目的。

**適用範圍**　wholeDepends 指部分的存在和形式有赖于它同整体的关系。reciprocal 指各部分在形式与结合上彼此产生。两者都以整个自然产物为参数，未逐个量化部分。整体理念在这里给判断者认识统一性的根据。

[`J5`](../lean/KantActivity.lean#L270) + [`J6`](../lean/KantActivity.lean#L273)

[按表推導 · Listed inputs](Routes.lean#L240) · [`Critiques.naturalEnd`](../lean/Critiques.lean#L256)

## Q16

**Transition from nature to freedom · 從自然到自由的過渡** · KU Introduction II, IX · §§83–84, 87 · Paper §4

“eben demselben” · [AA 5:175.36–37](https://www.korpora.org/Kant/aa05/175.html#z36) · [AA 5:176.01–15](https://www.korpora.org/Kant/aa05/176.html#z01) · [AA 5:195.13–30](https://www.korpora.org/Kant/aa05/195.html#z13) · [AA 5:196.01–22](https://www.korpora.org/Kant/aa05/196.html#z01) · [AA 5:197.05–15](https://www.korpora.org/Kant/aa05/197.html#z05) · [AA 5:431.23–33](https://www.korpora.org/Kant/aa05/431.html#z23) · [AA 5:435.15–35](https://www.korpora.org/Kant/aa05/435.html#z15) · [AA 5:436.01–02](https://www.korpora.org/Kant/aa05/436.html#z01) · [AA 5:450.04–16](https://www.korpora.org/Kant/aa05/450.html#z04)

導論第九節在「自然」後指明作為感性存在者的人的自然。實現終極目的的條件在此必須能夠設想。反思判斷力原已從考察自然的特殊規律出發，無須顧及實踐便預設了自然的合目的性。知性指向未規定的超感性基底，判斷力使它可被規定，理性通過實踐法則規定「正是這同一個」基底。康德由此說明兩種思維方式之間的過渡。§83 說到文化使人得以設定自己的目的，§84 說作為道德存在者的人是創造的終極目的，§87 說道德法則要求我們在世間努力促成由自由而可能的最高善。

In Introduction IX Kant specifies the nature of the human subject as a sensible being. We must be able to think the conditions for realizing the final end there. Reflective judgment already presupposes the purposiveness of nature in considering particular laws, independently of practical aims. The understanding points to an undetermined supersensible substratum. Judgment makes it determinable and reason determines that same substratum through the practical law. The transition is between ways of thinking. Section 83 treats culture as preparing us to set purposes, §84 identifies the human being as a moral being as the final end of creation, and §87 identifies the highest good possible through freedom as the end we are bound to promote in the world.

`∀l∀e [R(l) ∧ Laws(l) ∧ Final(e) ∧ Concerns(l,e) → Pass(l,e)]`

**命題回譯**　对每项探究和每个目的，若探究反思特殊经验规律，目的由自由法则规定为终极目的，且探究关乎该目的在自然中的实现条件，则就这一探究与目的而言，判断力使从自然概念的领域向自由概念的领域过渡成为可能。

**適用範圍**　M1 的 realize 表示负有努力实现的义务，M2 要求能设想自然的合规律性与实现这一目的相容。Concerns 限定探究所及的目的。same 将实践规定落在知性所指、判断力使之可规定的同一基底上。由此说这一次探究与这一个目的之间的过渡是可能的，另用 link。逐项配对来自论文的重构。

[`Q07`](../lean/KantActivity.lean#L330) + [`Q13`](../lean/KantActivity.lean#L348) + [`M1`](../lean/KantActivity.lean#L276) + [`M2`](../lean/KantActivity.lean#L279) + [`Passage.limit`](../lean/KantTree.lean#L262) + [`Passage.openTo`](../lean/KantTree.lean#L263) + [`Passage.same`](../lean/KantTree.lean#L264) + [`Passage.link`](../lean/KantTree.lean#L265)

[按表推導 · Listed inputs](Routes.lean#L247) · [`Critiques.transition`](../lean/Critiques.lean#L270)
