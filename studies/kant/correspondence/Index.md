# Kant’s arguments in the three Critiques · 康德三大批判的論證

[Reading guide · 對讀方法](README.md) · [English preprint](../preprints/kant-unity-en.pdf) · [Lean examples](Routes.lean) · [Scope](Scope.lean) · [Countermodels](TextTests.lean)

The short German expressions help locate the passages in the Bonn Kant corpus. AA numbers give volume, page and, where indicated, printed lines. The formulas and interpretive notes are reconstructions. Each premise links to its definition. The last two links in each entry distinguish a check with the listed assumptions from the paper’s proof.

短引供定位。AA 標示學院版卷、頁及所選行號，A、B 為《純粹理性批判》兩版頁碼。下列公式與兩種語言的說明均屬重構。點前提代號可查定義，點「按表推導」可看只用該列前提的證明。同一命題的兩條自律論證分列。第三類比在二十一項以外。

R denotes reflection. Laws restricts it to the particular empirical laws of nature. These conditions form lawReflection in Lean. Final designates the final end prescribed by freedom. Concerns relates an inquiry to the conditions for realizing that end. Correct records correct subsumption in this case.

R 表示反思，Laws 將問題限定於自然的特殊經驗規律，兩者合為 Lean 的 lawReflection。Final 表示自由法則所規定的終極目的，Concerns 表示這次探究涉及其實現條件，Correct 表示此例涵攝正確。

[Q01](#q01) · [Q02](#q02) · [Q17](#q17) · [Q03](#q03) · [Q18](#q18) · [Q19](#q19) · [Q04](#q04) · [Q05](#q05) · [Q06](#q06) · [Q07K](#q07k) · [Q07G](#q07g) · [Q11](#q11) · [Q12](#q12) · [Q21](#q21) · [Q08](#q08) · [Q09](#q09) · [Q10](#q10) · [Q13](#q13) · [Q14](#q14) · [Q20](#q20) · [Q15](#q15) · [Q16](#q16)

## Q01

**Sensible conditions of cognition · 理論認識的感性條件** · A50–51/B74–76 · B146–148 · A34/B50–51 · Paper §2

“ein Gegenstand gegeben” · [AA 3:60.13–27](https://www.korpora.org/kant/aa03/060.html) · [AA 3:74.09–18](https://www.korpora.org/Kant/aa03/074.html) · [AA 3:75.09–20](https://www.korpora.org/Kant/aa03/075.html) · [AA 3:116.34–35](https://www.korpora.org/Kant/aa03/116.html) · [AA 3:117.01–31](https://www.korpora.org/Kant/aa03/117.html)

康德問，範疇在何種用法下能使我們認識一件事物。人能思維一個概念，與此概念相應的事物仍須能在直觀中給予。A1 說明兩種能力如何合作。T1 取 §22 的限制，把待認識者限於現實事物，數學對純直觀的規定另有其用。

Kant asks when a category can yield cognition of a thing. A1 joins the thought of the object to the intuition in which it can be given. T1 applies the restriction in §22 to real things. Mathematical determination of a pure intuition has a different scope.

`∀x [Know(x) → Think(x) ∧ E(x) ∧ Time(x)]`

**命題回譯**　就主体所认识的每一对象而言，主体思维它，它是可能经验的对象，并且处在时间中。

**適用範圍**　Know 取对现实事物的理论认识。三个必要条件合在一起，也没有给出认识的充分条件。

[`A1`](../lean/KantActivity.lean#L130) + [`T1`](../lean/KantActivity.lean#L147) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153)

[按表推導 · Listed inputs](Routes.lean#L11) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q02

**Forms of outer appearances · 外部顯象的時空形式** · A23/B38 · A34/B50–51 · Paper §2

“mittelbar” · [AA 3:52.20–26](https://www.korpora.org/Kant/aa03/052.html) · [AA 3:60.13–27](https://www.korpora.org/kant/aa03/060.html)

要把兩種感覺表象為分處不同地點，已須有空間表象。時間何以也適用於外部顯象？表象外物時，表象本身是心靈的一種狀態，因而受內感官的時間形式制約。T4、T5 和 T3 分別保存這兩步。

Representing sensations as located apart already presupposes space. Time applies to outer appearances by a further consideration. A representation of something outside us is itself a state of the mind, subject to the form of inner sense. T4 and T5 give the spatial argument and T3 the temporal one.

`∀x [Out(x) → Time(x) ∧ Sp(x)]`

**命題回譯**　凡呈现给主体的外部显象，既在时间中，又在空间中。

**適用範圍**　内感官所受的时间条件也适用于外物的表象。由此无法把空间条件推及一切内感受。

[`T4`](../lean/KantActivity.lean#L156) + [`T5`](../lean/KantActivity.lean#L159) + [`T3`](../lean/KantActivity.lean#L153)

[按表推導 · Listed inputs](Routes.lean#L20) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q17

**Transcendental ideality · 時空的先驗觀念性** · A26–28/B42–44 · A32–36/B49–53 · Paper §2

“absolute Realität” · [AA 3:55.02–11](https://www.korpora.org/Kant/aa03/055.html) · [AA 3:56.09–19](https://www.korpora.org/Kant/aa03/056.html) · [AA 3:59.18–29](https://www.korpora.org/Kant/aa03/059.html) · [AA 3:61.12–25](https://www.korpora.org/Kant/aa03/061.html)

康德說空間對一切能在外感官中出現的對象普遍有效。同一句話若刪掉顯現於我們這一條件，就改變了斷言的範圍。I2 記下這一限制。原文還直接否定空間是物自身的屬性，Q17 只取其中關於可轉用範圍的推論。

Kant states the condition under which the spatial claim holds universally. Dropping the reference to our mode of intuition changes its scope. I2 records this restriction. Kant also expressly denies that space represents a property of things in themselves. Q17 captures only the restriction on transfer.

`∀z [ST(z) → Limit(z)]`

**命題回譯**　凡属人的时空直观形式，其适用都限于显象。

**適用範圍**　Limit 限制把这种形式转用于物自身的推论。它仍然容许对显象的普遍有效性。

[`I1`](../lean/KantActivity.lean#L285) + [`I2`](../lean/KantActivity.lean#L288)

[按表推導 · Listed inputs](Routes.lean#L28) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q03

**Applicability of a category to an object of experience · 經驗對象適用某一範疇** · B136–137 · B143 · B159–163 · Paper §2

“Functionen zu urtheilen” · [AA 3:111.04–15](https://www.korpora.org/kant/aa03/111.html) · [AA 3:115.05–18](https://www.korpora.org/Kant/aa03/115.html) · [AA 3:124.27–35](https://www.korpora.org/Kant/aa03/124.html) · [AA 3:125.01–15](https://www.korpora.org/Kant/aa03/125.html) · [AA 3:125.17–23](https://www.korpora.org/Kant/aa03/125.html) · [AA 3:126.01–16](https://www.korpora.org/Kant/aa03/126.html) · [AA 3:127.12–28](https://www.korpora.org/Kant/aa03/127.html)

§26 要把 §20 的論證落到人的時空直觀。勾勒房屋的形狀須合於空間統一，康德指出其中起作用的是量的範疇。觀看水結冰時，他轉到原因。deduction 保留判斷機能 f 與範疇 k(f) 的對應。Q03 弱化為某一範疇適用，兩例所需的具體範疇由文本指明。

Section 26 applies §20 to our forms of intuition. Tracing the shape of a house brings the manifold under quantity. Observing water freeze brings its succession under causality. The lemma deduction keeps the judging function f and its category k(f). Q03 retains only existence, leaving identification of the particular category to the passage.

`∀x [E(x) → ∃c K(c,x)]`

**命題回譯**　对每个可能经验的对象，至少有一个范畴适用于它。

**適用範圍**　对象先于范畴量化。指定哪个范畴适用，还要看相应判断机能。

[`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`D3`](../lean/KantActivity.lean#L168) + [`D4`](../lean/KantActivity.lean#L171)

[按表推導 · Listed inputs](Routes.lean#L35) · [`Critiques.category`](../lean/Critiques.lean#L61)

## Q18

**Conditions of possible experience · 經驗條件的先天效力** · A158/B197 · Paper §2

“objective Gültigkeit” · [AA 3:145.21–28](https://www.korpora.org/Kant/aa03/145.html) · [AA 3:145.30–37](https://www.korpora.org/Kant/aa03/145.html) · [AA 3:146.28–35](https://www.korpora.org/Kant/aa03/146.html)

先天綜合判斷怎能關涉對象？康德把直觀的形式、想像力的綜合和統覺的統一聯繫到可能經驗。S1 取經驗之可能性的形式條件也制約經驗對象這一步，S2 將先天效力限定在這些對象上。

How can a synthetic judgment reach objects a priori? Kant connects the forms of intuition, synthesis by imagination and unity of apperception with possible experience. S1 carries its necessary formal conditions over to objects of experience. S2 states the resulting scope of validity.

`∀p [Need(p) → Valid(p)]`

**命題回譯**　凡为经验综合所必需的原则，都对经验对象先天有效。

**適用範圍**　必要性是前提。哪些原则符合这一前提，须分别考察。

[`S1`](../lean/KantActivity.lean#L291) + [`S2`](../lean/KantActivity.lean#L294)

[按表推導 · Listed inputs](Routes.lean#L45) · [`Critiques.objectiveValidity`](../lean/Critiques.lean#L68)

## Q19

**What persists through alteration · 變化中的持存者** · A182–184/B224–227 · B232–233 · Paper §2

“beharrt die Substanz” · [AA 3:162.04–23](https://www.korpora.org/Kant/aa03/162.html) · [AA 3:163.22–32](https://www.korpora.org/Kant/aa03/163.html) · [AA 3:166.01–05](https://www.korpora.org/Kant/aa03/166.html) · [AA 3:166.16–26](https://www.korpora.org/Kant/aa03/166.html)

要知覺一物改變，兩個相繼的規定須屬於某個仍然存在的東西。時間本身無法被知覺，reference 因而在顯象中尋找持存的參照。identify 把它判作實體。Q19 只處理變化的承擔者，第一類比還論及實體量的守恆。

Perceiving an alteration requires successive determinations of something that endures. Since time itself cannot be perceived, reference requires a persisting correlate in appearance. The step identify treats it as substance. Q19 covers the bearer of change. The First Analogy also addresses conservation of the quantity of substance.

`∀x [Ch(x) → Sub(x)]`

**命題回譯**　对每个经验中的变化，须有持存的实体作为变化的承担者。

**適用範圍**　Sub 将对持存者的要求记作关于该变化的谓词。式中没有另行量化实体或说明如何认出它。

[`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153) + [`C1`](../lean/KantActivity.lean#L174) + [`TimeLinks.objChange`](../lean/KantTree.lean#L203) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.reference`](../lean/KantTree.lean#L205) + [`TimeLinks.persist`](../lean/KantTree.lean#L206) + [`D4`](../lean/KantActivity.lean#L171) + [`TimeLinks.identify`](../lean/KantTree.lean#L207)

[按表推導 · Listed inputs](Routes.lean#L52) · [`Critiques.persistence`](../lean/Critiques.lean#L76)

## Q04

**Causality and succession · 因果律與客觀相繼** · B162–163 · A189–195/B234–240 · Paper §2

“nach einer Regel” · [AA 3:126.01–16](https://www.korpora.org/Kant/aa03/126.html) · [AA 3:166.01–05](https://www.korpora.org/Kant/aa03/166.html) · [AA 3:168.26–33](https://www.korpora.org/Kant/aa03/168.html) · [AA 3:169.25–35](https://www.korpora.org/Kant/aa03/169.html) · [AA 3:170.01–25](https://www.korpora.org/Kant/aa03/170.html) · [AA 3:170.29–37](https://www.korpora.org/Kant/aa03/170.html) · [AA 3:171.09–17](https://www.korpora.org/Kant/aa03/171.html)

觀看房屋時可以先看屋頂也可以先看地基。若船正順流而下，對它這次運動的把握就有規定的先後。兩例都有知覺相繼，問題在於後一狀態如何由先行條件取得確定的位置。order 把這個要求落到依規則的相繼，cause 和 causal 才指出相應的範疇。

One may inspect the roof first or begin below. The same passage of the ship downstream imposes an order on apprehension. Since perceptions succeed one another in both cases, Kant must explain what fixes the position of the later state. The premise order supplies succession by a rule. The premises cause and causal identify the category.

`∀x [Ch(x) → Caus(x)]`

**命題回譯**　每一个变化都服从因果规则。

**適用範圍**　变化指经验中有客观次序的变化。先后看到两样东西，尚未给出这一前提。

[`Q19`](../lean/KantActivity.lean#L366) + [`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153) + [`C1`](../lean/KantActivity.lean#L174) + [`TimeLinks.objChange`](../lean/KantTree.lean#L203) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.bearer`](../lean/KantTree.lean#L208) + [`TimeLinks.order`](../lean/KantTree.lean#L209) + [`TimeLinks.cause`](../lean/KantTree.lean#L210) + [`D4`](../lean/KantActivity.lean#L171) + [`TimeLinks.causal`](../lean/KantTree.lean#L211)

[按表推導 · Listed inputs](Routes.lean#L75) · [`Critiques.succession`](../lean/Critiques.lean#L85)

## III. Analogie

**Simultaneity · 同時性** · A211–213/B256–259 · Paper §2

“am Monde” · [AA 3:180](https://www.korpora.org/Kant/aa03/180.html) · [AA 3:181.03–27](https://www.korpora.org/Kant/aa03/181.html) · [AA 3:182.01–16](https://www.korpora.org/Kant/aa03/182.html) · [AA 3:182.17–26](https://www.korpora.org/Kant/aa03/182.html)

月球與地球可以先後由任一方被知覺。兩次觀看如何成為同時存在的經驗？康德設想彼此全無影響的實體，說明連續觀看無從給出它們在同一時間中的相互位置。interact 採納這一推論，community 保留直接或間接的交互作用。

One can look first at the moon or first at the earth. Kant asks how the two perceptions yield experience of coexistence. He considers substances isolated from all influence, for which the perceptions would supply no reciprocal determination in one time. The steps interact and community permit indirect as well as direct interaction.

`∀x [Together(x) → Reciprocal(x)]`

**命題回譯**　凡被經驗為同時存在的情形，都須有相互作用。

**適用範圍**　這是另列的第三類比。先後知覺兩物尚未給出同時存在的判斷。

[`D1`](../lean/KantActivity.lean#L162) + [`D2`](../lean/KantActivity.lean#L165) + [`A2`](../lean/KantActivity.lean#L133) + [`T2`](../lean/KantActivity.lean#L150) + [`T3`](../lean/KantActivity.lean#L153) + [`TimeLinks.coexists`](../lean/KantTree.lean#L212) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.interact`](../lean/KantTree.lean#L213) + [`D4`](../lean/KantActivity.lean#L171) + [`TimeLinks.community`](../lean/KantTree.lean#L214)

[按表推導 · Listed inputs](Routes.lean#L100) · [`Critiques.simultaneity`](../lean/Critiques.lean#L95)

## Q05

**Regress in the series of conditions · 條件系列的回溯** · A307/B364 · A508–509/B536–537 · Paper §2

“regulatives Princip” · [AA 3:242.26–35](https://www.korpora.org/Kant/aa03/242.html) · [AA 3:243.01–08](https://www.korpora.org/Kant/aa03/243.html) · [AA 3:348.29–33](https://www.korpora.org/Kant/aa03/348.html) · [AA 3:349.01–14](https://www.korpora.org/Kant/aa03/349.html) · [AA 3:349.18–24](https://www.korpora.org/Kant/aa03/349.html) · [AA 3:351.04–20](https://www.korpora.org/Kant/aa03/351.html)

理性要求尋求條件的完全性。到了二律背反的解決，康德還要判定這項要求如何指導顯象系列的回溯。已給定一個人，追溯其祖先與分割直觀中給定的整體，回溯方式有別。A3、R1 只取經驗系列中不得任意停在絕對無條件者這一規則。

Reason seeks completeness of conditions. In resolving the antinomy Kant asks how this demand directs the regress among appearances. Tracing the ancestry of a given person differs from dividing a whole given in intuition. A3 and R1 retain their common prescription for empirical series, to continue the inquiry without positing an absolutely unconditioned stopping point.

`∀b [(Cond(b) ∧ EmpiricalSeries(b)) → Next(b)]`

**命題回譯**　对每个已给定的有条件者，若其条件属于经验系列，就应继续追索条件。

**適用範圍**　Next 表示继续追索的要求。式中没有给出一个完成的条件总体。

[`A3`](../lean/KantActivity.lean#L136) + [`R1`](../lean/KantActivity.lean#L183)

[按表推導 · Listed inputs](Routes.lean#L120) · [`Critiques.regress`](../lean/Critiques.lean#L102)

## Q06

**Practical reality of freedom · 自由的實踐實在性** · KpV §§5–7 · Paper §3

“Factum der Vernunft” · [AA 5:4](https://www.korpora.org/Kant/aa05/004.html) · [AA 5:28.31–38](https://www.korpora.org/Kant/aa05/028.html) · [AA 5:29.01–09](https://www.korpora.org/Kant/aa05/029.html) · [AA 5:29.24–35](https://www.korpora.org/Kant/aa05/029.html) · [AA 5:30.27–39](https://www.korpora.org/Kant/aa05/030.html) · [AA 5:31.07–13](https://www.korpora.org/Kant/aa05/031.html) · [AA 5:31.24–37](https://www.korpora.org/Kant/aa05/031.html) · [AA 5:47.21–30](https://www.korpora.org/Kant/aa05/047.html)

§5 假定單憑立法形式就能規定意志，問這個意志具有何種性質。§6 的附註改問我們從何處認識自由。受威脅的證人承認自己能拒絕作偽證，仍未敢預告自己的行動。§7 才稱根本法則的意識為理性的事實。P0、P1 取後一條認識進路，P2 回用 §5。

Section 5 asks what a will must be like given determination by legislative form alone. The remark to §6 asks how we become aware of freedom. The witness concedes that he can refuse false testimony while hesitating to predict his action. Section 7 names consciousness of the law a fact of reason. P0 and P1 take that epistemic starting point and P2 returns to §5.

`Free`

**命題回譯**　主体具有自由。

**適用範圍**　这是证明的目标。由法则意识认识自由的步骤在 P0 至 P2 中。承认自己能够拒绝作伪证，仍容许实际屈从。

[`P0`](../lean/KantActivity.lean#L186) + [`P1`](../lean/KantActivity.lean#L189) + [`P2`](../lean/KantActivity.lean#L192)

[按表推導 · Listed inputs](Routes.lean#L127) · [`Critiques.freedom`](../lean/Critiques.lean#L143)

## Q07K

**Autonomy and universal legislation · 自律與普遍立法** · KpV §§4, 6–8 · Paper §3

“dennoch bestimmbar” · [AA 5:27.07–19](https://korpora.org/Kant/aa05/027.html) · [AA 5:29.12–22](https://www.korpora.org/Kant/aa05/029.html) · [AA 5:30.38–39](https://www.korpora.org/Kant/aa05/030.html) · [AA 5:33.08–21](https://www.korpora.org/Kant/aa05/033.html) · [AA 5:34.11–29](https://www.korpora.org/Kant/aa05/034.html)

§6 現在給定自由，問仍能必然規定這個意志的是什麼。F3 保留它仍能受法則規定。F4 依 §6 對法則所含質料和形式的窮盡區分排除質料。§8 將形式下的規定解作自己的立法，這一步列在 F5。§7 已陳述普遍立法的要求。

Given freedom, §6 asks what can still determine the will necessarily. F3 preserves determinability by law. F4 uses the exhaustive division of the law into matter and form in §6. F5 takes up the identification of positive freedom with legislation of one’s own in §8. The requirement of universal legislation has already appeared in §7.

`Aut ∧ Test`

**命題回譯**　主体的意志自律，其准则须经普遍立法的检验。

**適用範圍**　《奠基》的路线以自由为前提。第二批判的路线另从立法形式讨论意志如何受规定。相同的结论保留两组前提。

[`Q06`](../lean/KantActivity.lean#L327) + [`F3`](../lean/KantActivity.lean#L201) + [`F4`](../lean/KantActivity.lean#L204) + [`F5`](../lean/KantActivity.lean#L207) + [`P3`](../lean/KantActivity.lean#L210)

[按表推導 · Listed inputs](Routes.lean#L135) · [`Critiques.autonomyKpV`](../lean/Critiques.lean#L147)

## Q07G

**Autonomy and universal legislation · 自律與普遍立法** · GMS III · Paper §3

“sich selbst ein Gesetz” · [AA 4:446.07–24](https://www.korpora.org/Kant/aa04/446.html) · [AA 4:447.01–10](https://www.korpora.org/Kant/aa04/447.html) · [AA 4:447.26–35](https://www.korpora.org/Kant/aa04/447.html) · [AA 4:448.05–20](https://www.korpora.org/Kant/aa04/448.html)

《奠基》第三章以意志為一種因果性。自由的因果性依循何種法則？F1 保留合法則性與不受外因規定兩項。F2 把兩項合讀為自律。此處 Q06 只作自由的假定，下一段才問憑何將自由歸給理性存在者。

Part III begins with the will as a kind of causality. Under what law can free causality act? F1 keeps lawfulness and independence from alien causes. F2 reads these together as autonomy. Here Q06 names the assumption of freedom. The next argument asks on what grounds to attribute freedom to rational beings.

`Aut ∧ Test`

**命題回譯**　主体的意志自律，其准则须经普遍立法的检验。

**適用範圍**　《奠基》的路线以自由为前提。第二批判的路线另从立法形式讨论意志如何受规定。相同的结论保留两组前提。

[`Q06`](../lean/KantActivity.lean#L327) + [`F1`](../lean/KantActivity.lean#L195) + [`F2`](../lean/KantActivity.lean#L198) + [`P3`](../lean/KantActivity.lean#L210)

[按表推導 · Listed inputs](Routes.lean#L149) · [`Critiques.autonomy`](../lean/Critiques.lean#L154)

## Q11

**Duty to promote the highest good · 促進最高善的義務** · KpV Dialectic II · RGV Preface · Paper §3

“das ganze Object” · [AA 5:109.17–26](https://www.korpora.org/Kant/aa05/109.html) · [AA 5:110.01–12](https://www.korpora.org/Kant/aa05/110.html) · [AA 5:110.29–35](https://www.korpora.org/Kant/aa05/110.html) · [AA 5:114.02–09](https://www.korpora.org/Kant/aa05/114.html) · [AA 5:119.11–18](https://www.korpora.org/Kant/aa05/119.html) · [AA 6:4.11–20](https://www.korpora.org/Kant/aa06/004.html) · [AA 6:5.01–21](https://www.korpora.org/Kant/aa06/005.html) · [AA 6:6](https://www.korpora.org/Kant/aa06/006.html)

法則既已規定意志，人還須如何看待行動的結果？《宗教》序言說明人何以需要為行動設想一個終極目的。第二批判把德性及與德性相稱的幸福合為完滿的善。G1 取兩處合讀所得的綜合命題，要求人促進這個整體。

Once the law has determined the will, what concern can agents have for the outcome? The preface to Religion explains the human need to conceive a final end. The second Critique joins virtue and happiness proportioned to it in the complete good. G1 takes the duty to promote this whole as a synthetic premise drawn from the two passages.

`Fin → Duty`

**命題回譯**　如果主体是依目的行动的有限者，就有义务促进最高善。

**適用範圍**　G1 把普遍立法的要求同促进最高善联系起来。促进的义务本身尚未给出最高善可实现的前提。

[`Q07`](../lean/KantActivity.lean#L330) + [`G1`](../lean/KantActivity.lean#L237)

[按表推導 · Listed inputs](Routes.lean#L161) · [`Critiques.highestGood`](../lean/Critiques.lean#L160)

## Q12

**Practical postulates of immortality and God · 靈魂不朽與上帝存在的實踐懸設** · KpV Dialectic II, IV–V · Paper §3

“Unsterblichkeit der Seele” · [AA 5:119.11–18](https://www.korpora.org/Kant/aa05/119.html) · [AA 5:122.04–23](https://www.korpora.org/Kant/aa05/122.html) · [AA 5:124.07–21](https://www.korpora.org/Kant/aa05/124.html) · [AA 5:125.01–06](https://www.korpora.org/Kant/aa05/125.html) · [AA 5:125.07–33](https://www.korpora.org/Kant/aa05/125.html) · [AA 5:126.01–09](https://www.korpora.org/Kant/aa05/126.html) · [AA 5:132.09–29](https://www.korpora.org/Kant/aa05/132.html)

在 AA 5:125 的括號裡，康德從應當促進最高善轉到預設最高善本身可能。G2 保留這一轉折。完全相合要求無盡進展及同一人格的延續。德福相稱則要求設想具有知性與意志的自然創始者。義務所指向的是促進最高善，上帝存在在此是實踐理性的需要。AA 5:132 另列自由。

The parenthesis at 5:125 moves from a duty to promote the highest good to the presupposition that this good is possible. G2 registers that move. Complete conformity calls for endless progress of the same person. Proportionate happiness calls for an intelligent cause of nature endowed with will. The duty concerns promotion of the good. Belief in God answers a practical need. The list at 5:132 also includes freedom.

`Fin → Imm ∧ God`

**命題回譯**　如果主体是依目的行动的有限者，就须在实践上悬设灵魂不朽和上帝存在。

**適用範圍**　两项悬设分别涉及无尽的道德进展和德福相称。由促进的义务到对象的可能性另用了 G2。

[`Q11`](../lean/KantActivity.lean#L342) + [`G2`](../lean/KantActivity.lean#L240) + [`G3`](../lean/KantActivity.lean#L243) + [`G4`](../lean/KantActivity.lean#L246) + [`G5`](../lean/KantActivity.lean#L249) + [`G6`](../lean/KantActivity.lean#L252) + [`G7`](../lean/KantActivity.lean#L255)

[按表推導 · Listed inputs](Routes.lean#L168) · [`Critiques.postulates`](../lean/Critiques.lean#L174)

## Q21

**Duties as divine commands · 義務作為神的命令** · KpV Dialectic II · RGV IV · Paper §3

“göttlicher Gebote” · [AA 5:129.09–15](https://www.korpora.org/Kant/aa05/129.html) · [AA 5:129.16–30](https://www.korpora.org/kant/aa05/129.html) · [AA 6:153](https://www.korpora.org/Kant/aa06/153.html) · [AA 6:153.28–29](https://www.korpora.org/Kant/aa06/153.html)

康德先交代法則如何藉最高善引向宗教，再說在宗教中如何理解義務。G8 取後一步，將每個自由意志本有的法則承認為神的命令。AA 6:153 的註也排除另有一組向上帝履行的特殊義務。

The law leads through the highest good to religion. G8 takes up how antecedently binding laws of every free will are then recognized as divine commands. The note at 6:153 also rules out a further class of duties owed directly to God.

`Fin → Divine`

**命題回譯**　如果主体是依目的行动的有限者，就应将自身的义务视为神的命令。

**適用範圍**　G8 解释如何看待已有的义务。从这一步得不出另有一组对上帝的特殊义务。

[`Q07`](../lean/KantActivity.lean#L330) + [`Q11`](../lean/KantActivity.lean#L342) + [`G2`](../lean/KantActivity.lean#L240) + [`G3`](../lean/KantActivity.lean#L243) + [`G6`](../lean/KantActivity.lean#L252) + [`G7`](../lean/KantActivity.lean#L255) + [`G8`](../lean/KantActivity.lean#L309)

[按表推導 · Listed inputs](Routes.lean#L183) · [`Critiques.religion`](../lean/Critiques.lean#L181)

## Q08

**Humanity as an end in itself · 人性作為目的自身** · GMS II · Paper §3

“niemals bloß als Mittel” · [AA 4:428](https://www.korpora.org/Kant/aa04/428.html) · [AA 4:429.02–12](https://www.korpora.org/Kant/aa04/429.html) · [AA 4:430.11–27](https://www.korpora.org/Kant/aa04/430.html)

為何我把自己的存在表象為目的，會約束我對待另一個人的方式？H1 取康德關於同一理性根據的懸設，H2 以這一根據對每一立法者有效為前提。H3 的要求同時及於自己與他人。AA 4:430 還問，成全自己的能力和促進他人目的各要求什麼。

Why should regarding my own existence as an end constrain my treatment of another? H1 uses Kant’s postulate of a common rational ground. H2 gives that ground force for every legislator. H3 applies to humanity in one’s own person and in others. Kant goes on to consider cultivation of one’s powers and promotion of others’ ends.

`∀y [(y = s ∨ Other(y)) → Respect(y)]`

**命題回譯**　对主体自己和每一位其他理性者，主体都应尊重其人性为目的自身。

**適用範圍**　同一理性根据何以也约束我对待他人的方式，取决于 H1、H2。各项具体义务还须另行论证。

[`Q07`](../lean/KantActivity.lean#L330) + [`H1`](../lean/KantActivity.lean#L213) + [`H2`](../lean/KantActivity.lean#L216) + [`H3`](../lean/KantActivity.lean#L219)

[按表推導 · Listed inputs](Routes.lean#L195) · [`Critiques.humanity`](../lean/Critiques.lean#L216)

## Q09

**Right and coercion · 法權與強制權能** · MS, Rechtslehre §§C–D · Paper §3

“Hindernisses der Freiheit” · [AA 6:230](https://www.korpora.org/Kant/aa06/230.html) · [AA 6:231.26–32](https://www.korpora.org/Kant/aa06/231.html) · [AA 6:232.21–29](https://www.korpora.org/Kant/aa06/232.html)

何種強制能與人人的外在自由並存？若某種自由的運用本身妨礙了普遍法則下的自由，抵抗這個妨礙的強制才在所問的關係中取得根據。L1 把抵抗的對象列明，L2、L3 將這一步接回法權的普遍原則。

Which coercion can coexist with everyone’s external freedom? Kant considers a use of choice that itself obstructs freedom under universal laws. L1 specifies the obstruction opposed by the coercion. L2 and L3 relate that opposition to the universal principle of right.

`∀a [Resist(a) → Right(a)]`

**命題回譯**　每一个阻止侵害外在自由的行动，在其阻止这种妨碍的关系上合乎法权。

**適用範圍**　Resist 已限定所抵抗的是对普遍法则下自由的妨碍。判定一个具体行为是否符合此条件仍须给出理由。

[`L1`](../lean/KantActivity.lean#L222) + [`L2`](../lean/KantActivity.lean#L225) + [`L3`](../lean/KantActivity.lean#L228)

[按表推導 · Listed inputs](Routes.lean#L204) · [`Critiques.right`](../lean/Critiques.lean#L220)

## Q10

**Duty to enter a civil condition · 進入公民狀態的義務** · MS, Rechtslehre §44 · Paper §3

“bürgerlichen Zustand” · [AA 6:307.08–12](https://www.korpora.org/Kant/aa06/307.html) · [AA 6:312.04–21](https://korpora.org/Kant/aa06/312.html) · [AA 6:312.22–33](https://www.korpora.org/Kant/aa06/312.html)

即便當事人都善良且愛好公正，財產爭議仍可能沒有能作有效判決的法官。康德從各自片面決定權利的處境說明為何無法避免交往的人須共同進入公共法權狀態。L4 記裁決的缺位，L5 表達離開這種狀態的義務。

Even well-disposed parties who love justice may lack a judge competent to settle a disputed title. Kant starts from unilateral determinations of right among parties whose interaction is unavoidable. L4 records the lack of binding adjudication. L5 gives the obligation to enter a public legal condition together.

`∀v [Priv(v) → Civil(v)]`

**命題回譯**　在每个交往无法避免而权利仍由私人各自裁断的处境中，主体都应进入公民状态。

**適用範圍**　Civil 表示义务。主体实际会怎样行动，命题未作预测。

[`L4`](../lean/KantActivity.lean#L231) + [`L5`](../lean/KantActivity.lean#L234)

[按表推導 · Listed inputs](Routes.lean#L212) · [`Critiques.right`](../lean/Critiques.lean#L220)

## Q13

**Formal purposiveness of nature · 自然的形式合目的性** · KU Introduction IV–V · Paper §4

“weder der Natur ein Gesetz” · [AA 5:179.19–26](https://www.korpora.org/Kant/aa05/179.html) · [AA 5:180.05–16](https://www.korpora.org/kant/aa05/180.html) · [AA 5:180.21–28](https://www.korpora.org/kant/aa05/180.html) · [AA 5:183.05–10](https://www.korpora.org/Kant/aa05/183.html) · [AA 5:183.22–35](https://www.korpora.org/Kant/aa05/183.html) · [AA 5:185.14–22](https://www.korpora.org/Kant/aa05/185.html) · [AA 5:185.23–37](https://www.korpora.org/Kant/aa05/185.html) · [AA 5:186.01–07](https://www.korpora.org/Kant/aa05/186.html) · [AA 5:186.11–16](https://www.korpora.org/Kant/aa05/186.html)

一切變化都有原因，為何還須一條原則來尋求經驗規律？就算每一變化都有原因，具體規律仍可能紛繁到人無從歸類。J1 在只給出特殊者時要求尋求普遍者，J2 說明要尋找規律間的聯繫就得預設人能認識的秩序。A5 另從探究所需的線索重建 AA 5:185 的理由。判斷力將這條法則給自己的反思。

Every alteration has a cause. Why does inquiry into empirical laws require another principle? Even under universal causality the specific laws might be too diverse for us to classify. J1 requires a search for higher principles in this setting. J2 presupposes order accessible to us as a condition of that search. A5 reconstructs the role of the guiding thread at 5:185. Judgment gives the law to its own reflection.

`∀l [(R(l) ∧ Laws(l)) → Z(l)]`

**命題回譯**　凡主体对自然的特殊经验规律作反思的探究，都须预设自然的形式合目的性。

**適用範圍**　两个条件共同限定探究的范围。这里提出反思所需的预设，尚未断言自然本身出于设计。

[`J1`](../lean/KantActivity.lean#L258) + [`J2`](../lean/KantActivity.lean#L261)

[按表推導 · Listed inputs](Routes.lean#L219) · [`Critiques.purposiveness`](../lean/Critiques.lean#L247)

## Q14

**Entitlement to demand assent · 要求他人贊同的資格** · KU §§21, 38 · Paper §4

“subjectiven Bedingungen” · [AA 5:238.19–29](https://www.korpora.org/Kant/aa05/238.html) · [AA 5:239.03–10](https://www.korpora.org/Kant/aa05/239.html) · [AA 5:239.24–33](https://www.korpora.org/Kant/aa05/239.html) · [AA 5:290](https://www.korpora.org/Kant/aa05/290.html) · [AA 5:290.17–24](https://www.korpora.org/Kant/aa05/290.html) · [AA 5:291.03–10](https://www.korpora.org/Kant/aa05/291.html)

鑑賞者憑何要求別人贊同這一次判斷？§21 從認識的可傳達性回溯諸能力的共同條件。§38 及其附註保留個案涵攝出錯的可能。J4 把正確涵攝另列，因此一般資格可以成立，這一次要求贊同的根據仍待檢查。

What entitles the judge to demand assent in this case? Section 21 traces communicability back to shared conditions of cognition. Section 38 and its note allow error in applying them. J4 requires correct subsumption separately, so the general entitlement leaves the individual application open to examination.

`∀t [Taste(t) ∧ Correct(t) ∧ Comm → Claim(t)]`

**命題回譯**　对每个纯粹鉴赏判断，若该例涵摄正确且认识能普遍传达，主体就有资格要求赞同。

**適用範圍**　正确涵摄须逐例成立。要求赞同的资格不保证人人事实上赞同。

[`J3`](../lean/KantActivity.lean#L264) + [`J4`](../lean/KantActivity.lean#L267)

[按表推導 · Listed inputs](Routes.lean#L226) · [`Critiques.taste`](../lean/Critiques.lean#L250)

## Q20

**Genius and fine art · 天才與美的藝術** · KU §46 · Paper §4

“Naturgabe” · [AA 5:306.13–19](https://www.korpora.org/Kant/aa05/306.html) · [AA 5:307.11–32](https://www.korpora.org/Kant/aa05/307.html) · [AA 5:308.01–16](https://www.korpora.org/Kant/aa05/308.html) · [AA 5:309.28–34](https://www.korpora.org/Kant/aa05/309.html)

藝術製作依循規則，對作品美的評判又無法從確定概念的規則導出。§46 所問的是製作的規則從何而來。K2 採用康德的解答，透過藝術家的自然稟賦，規則表現在足以作範例的作品中。§47 還說到後學如何從作品取得規則。

Art requires rules, yet no conceptual rule yields a judgment of beauty. Section 46 asks where a rule of production can come from. K2 adopts Kant’s answer that the artist’s natural endowment gives the rule through exemplary work. Section 47 considers how a successor learns from the work.

`∀h [Art(h) → Genius(h)]`

**命題回譯**　每件美的艺术作品，其制作都需要天才。

**適用範圍**　从制作需要规则且无法依照确定的配方制作，到天才给艺术以规则，用了 K2。

[`K1`](../lean/KantActivity.lean#L303) + [`K2`](../lean/KantActivity.lean#L306)

[按表推導 · Listed inputs](Routes.lean#L233) · [`Critiques.genius`](../lean/Critiques.lean#L253)

## Q15

**Organisms and natural ends · 有機體與自然目的** · KU §§65–66 · Paper §4

“sich selbst organisirendes Wesen” · [AA 5:373.05–25](https://www.korpora.org/Kant/aa05/373.html) · [AA 5:374.04–21](https://www.korpora.org/Kant/aa05/374.html) · [AA 5:374.09–21](https://www.korpora.org/Kant/aa05/374.html) · [AA 5:375.17–28](https://www.korpora.org/Kant/aa05/375.html) · [AA 5:376.11–23](https://www.korpora.org/Kant/aa05/376.html)

鐘錶的齒輪能傳遞運動，卻不能彼此製造。要在一個自然產物上判斷部分的存在與形式如何由整體而可能，還須看到各部分彼此生成。J5 記兩項關係，J6 說明在反思中把這個產物當作自然目的來判斷。

The wheels of a watch transmit motion but do not produce each other. To judge how a natural product’s parts depend on the whole for their existence and form, Kant also requires reciprocal production. J5 records both relations. J6 licenses judging the product as a natural end in reflection.

`∀o [Org(o) → End(o)]`

**命題回譯**　每一个有机组织的产物，都应被判断为自然目的。

**適用範圍**　Org 涉及部分之间彼此生成的关系。单有齿轮传递运动的关系，尚不能满足这个条件。

[`J5`](../lean/KantActivity.lean#L270) + [`J6`](../lean/KantActivity.lean#L273)

[按表推導 · Listed inputs](Routes.lean#L240) · [`Critiques.naturalEnd`](../lean/Critiques.lean#L256)

## Q16

**Transition from nature to freedom · 從自然到自由的過渡** · KU Introduction II, IX · Paper §4

“eben demselben” · [AA 5:176.05–09](https://www.korpora.org/Kant/aa05/176.html) · [AA 5:195.13–30](https://www.korpora.org/Kant/aa05/195.html) · [AA 5:196.01–22](https://www.korpora.org/Kant/aa05/196.html) · [AA 5:197.06–15](https://www.korpora.org/Kant/aa05/197.html) · [AA 5:435.17–23](https://www.korpora.org/Kant/aa05/435.html) · [AA 5:450.05–17](https://www.korpora.org/Kant/aa05/450.html)

自由的法則要求終極目的在感性世界中實現。自然的規律性如何容許這一效果？先看探究是否涉及這個目的在自然中實現的條件。對這一關係，判斷力讓知性留下的基底具有可規定性，理性依實踐法則規定同一基底。link 採取康德下一句給出的過渡。將這一論證逐案表示，是本模型的解釋選擇。

The law of freedom requires realization of the final end in the sensible world. How can nature’s lawfulness accommodate that effect? The inquiry must address conditions of its realization in nature. Judgment gives determinability to the substratum left undetermined by the understanding. Reason determines that same substratum through its practical law. The premise link adopts the ensuing claim about mediation. Representing this account case by case is an interpretive choice.

`∀l∀e [R(l) ∧ Laws(l) ∧ Final(e) ∧ Concerns(l,e) → Pass(l,e)]`

**命題回譯**　对每项探究和每个目的，若探究反思特殊经验规律，目的由自由法则规定为终极目的，且探究关乎它在自然中的实现条件，则就这两者有从自然到自由的过渡。

**適用範圍**　同一项探究须关乎同一个目的。缺少这层关系，不能将任意一次反思同任意目的拼合。

[`Q07`](../lean/KantActivity.lean#L330) + [`Q13`](../lean/KantActivity.lean#L348) + [`M1`](../lean/KantActivity.lean#L276) + [`M2`](../lean/KantActivity.lean#L279) + [`Passage.limit`](../lean/KantTree.lean#L262) + [`Passage.openTo`](../lean/KantTree.lean#L263) + [`Passage.same`](../lean/KantTree.lean#L264) + [`Passage.link`](../lean/KantTree.lean#L265)

[按表推導 · Listed inputs](Routes.lean#L247) · [`Critiques.transition`](../lean/Critiques.lean#L270)
