# Kant’s arguments in the three Critiques · 康德三大批判的論證

[Reading guide · 對讀方法](README.md) · [English preprint](../preprints/kant-unity-en.pdf) · [Lean examples](Routes.lean) · [Countermodels](TextTests.lean)

The short German expressions help locate the passages in the Bonn Kant corpus. AA numbers give volume, page and, where indicated, printed lines. The formulas and interpretive notes are reconstructions. Each premise links to its definition. The last two links in each entry distinguish a check with the listed assumptions from the paper’s proof.

短引供定位。AA 標示學院版卷、頁及所選行號，A、B 為《純粹理性批判》兩版頁碼。下列公式與兩種語言的說明均屬重構。點前提代號可查定義，點「按表推導」可看只用該列前提的證明。同一命題的兩條自律論證分列。第三類比在二十一項以外。

[Q01](#q01) · [Q02](#q02) · [Q17](#q17) · [Q03](#q03) · [Q18](#q18) · [Q19](#q19) · [Q04](#q04) · [Q05](#q05) · [Q06](#q06) · [Q07K](#q07k) · [Q07G](#q07g) · [Q11](#q11) · [Q12](#q12) · [Q21](#q21) · [Q08](#q08) · [Q09](#q09) · [Q10](#q10) · [Q13](#q13) · [Q14](#q14) · [Q20](#q20) · [Q15](#q15) · [Q16](#q16)

## Q01

**Sensible conditions of cognition · 理論認識的感性條件** · A50–51/B74–76 · B146–148 · A34/B50–51 · Paper §2

“ein Gegenstand gegeben” · [AA 3:74.09–18](https://www.korpora.org/Kant/aa03/074.html) · [AA 3:117.01–31](https://www.korpora.org/Kant/aa03/117.html) · [AA 3:60.13–27](https://www.korpora.org/kant/aa03/060.html)

人的對象認識要求給予和思維。T1 把給予限在實在對象可能的經驗直觀內。單單思維一個對象，不能由此判定它在時間中。

Cognition requires givenness and thought. T1 restricts givenness to possible empirical intuition of real objects. Merely thinking of an object does not place it in time.

`∀x [Know(x) → Think(x) ∧ E(x) ∧ Time(x)]`

[`A1`](../lean/KantActivity.lean#L117) + [`T1`](../lean/KantActivity.lean#L132) + [`T2`](../lean/KantActivity.lean#L135) + [`T3`](../lean/KantActivity.lean#L138)

[按表推導 · Listed inputs](Routes.lean#L11) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q02

**Forms of outer appearances · 外部顯象的時空形式** · A23/B38 · A34/B50–51 · Paper §2

“mittelbar” · [AA 3:52.20–26](https://www.korpora.org/Kant/aa03/052.html) · [AA 3:60.13–27](https://www.korpora.org/kant/aa03/060.html)

空間直接制約外部顯象。時間經由內感官間接制約它。結論中的合取不再顯示這項差別。

Space conditions outer appearances directly, time indirectly via inner sense. The conjunction loses the difference.

`∀x [Out(x) → Time(x) ∧ Sp(x)]`

[`T4`](../lean/KantActivity.lean#L141) + [`T5`](../lean/KantActivity.lean#L144) + [`T3`](../lean/KantActivity.lean#L138)

[按表推導 · Listed inputs](Routes.lean#L20) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q17

**Transcendental ideality · 時空的先驗觀念性** · A26–28/B42–44 · A32–36/B49–53 · Paper §2

“absolute Realität” · [AA 3:56.09–19](https://www.korpora.org/Kant/aa03/056.html) · [AA 3:61.12–25](https://www.korpora.org/Kant/aa03/061.html)

I2 排除把人的感性形式轉用於抽離這些條件來考察的物。它沒有對物自身作相反的時間或空間斷言。

I2 bars transferring the forms of human sensibility to things considered apart from those conditions. It licenses no contrary spatiotemporal predication.

`∀z [ST(z) → Limit(z)]`

[`I1`](../lean/KantActivity.lean#L270) + [`I2`](../lean/KantActivity.lean#L273)

[按表推導 · Listed inputs](Routes.lean#L28) · [`Critiques.aesthetic`](../lean/Critiques.lean#L44)

## Q03

**Validity of the categories · 範疇的客觀效力** · B136–137 · B143 · B159–163 · Paper §2

“Functionen zu urtheilen” · [AA 3:111.04–15](https://www.korpora.org/kant/aa03/111.html) · [AA 3:115.05–18](https://www.korpora.org/Kant/aa03/115.html) · [AA 3:124.27–35](https://www.korpora.org/Kant/aa03/124.html) · [AA 3:125.01–16](https://www.korpora.org/Kant/aa03/125.html) · [AA 3:126.01–16](https://www.korpora.org/Kant/aa03/126.html)

康德先在 §20 討論判斷機能，後於 §26 回到把握。證明由把握逆溯其條件。deduction 保留同一機能 f 與範疇 k(f) 的對應，Q03 只保留有某個範疇適用。

Kant discusses functions of judgment in §20 before returning to apprehension in §26. The proof starts from apprehension. The intermediate lemma retains f and k(f), while Q03 retains only the existence of a category.

`∀x [E(x) → ∃c K(c,x)]`

[`D1`](../lean/KantActivity.lean#L147) + [`D2`](../lean/KantActivity.lean#L150) + [`A2`](../lean/KantActivity.lean#L120) + [`D3`](../lean/KantActivity.lean#L153) + [`D4`](../lean/KantActivity.lean#L156)

[按表推導 · Listed inputs](Routes.lean#L35) · [`Critiques.category`](../lean/Critiques.lean#L61)

## Q18

**Conditions of possible experience · 經驗條件的先天效力** · A158/B197 · Paper §2

“objective Gültigkeit” · [AA 3:145.26–37](https://www.korpora.org/Kant/aa03/145.html)

S1 限於經驗得以可能的必要形式條件。若把一項研究中便利的做法也算作必要條件，推論的適用範圍便被擴大。

S1 concerns necessary formal conditions of possible experience. A convenience of a particular investigation would not qualify.

`∀p [Need(p) → Valid(p)]`

[`S1`](../lean/KantActivity.lean#L276) + [`S2`](../lean/KantActivity.lean#L279)

[按表推導 · Listed inputs](Routes.lean#L45) · [`Critiques.objectiveValidity`](../lean/Critiques.lean#L68)

## Q19

**Persistence of substance · 實體的持存** · A182–184/B224–227 · B232–233 · Paper §2

“beharrt die Substanz” · [AA 3:162.04–23](https://www.korpora.org/Kant/aa03/162.html) · [AA 3:166.01–05](https://www.korpora.org/Kant/aa03/166.html)

時間本身不受知覺。reference 要求顯象中的持存參照，identify 才將之判為實體。Q19 沒有表達實體量的守恆。

Time itself is not perceived. The proof requires a persisting reference in appearance and a judgment of substance. Q19 leaves the conservation of quantity unexpressed.

`∀x [Ch(x) → Sub(x)]`

[`D1`](../lean/KantActivity.lean#L147) + [`D2`](../lean/KantActivity.lean#L150) + [`A2`](../lean/KantActivity.lean#L120) + [`T2`](../lean/KantActivity.lean#L135) + [`T3`](../lean/KantActivity.lean#L138) + [`C1`](../lean/KantActivity.lean#L159) + [`TimeLinks.objChange`](../lean/KantTree.lean#L203) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.reference`](../lean/KantTree.lean#L205) + [`TimeLinks.persist`](../lean/KantTree.lean#L206) + [`D4`](../lean/KantActivity.lean#L156) + [`TimeLinks.identify`](../lean/KantTree.lean#L207)

[按表推導 · Listed inputs](Routes.lean#L52) · [`Critiques.persistence`](../lean/Critiques.lean#L76)

## Q04

**Causality and succession · 因果律與客觀相繼** · B162–163 · A189–195/B234–240 · Paper §2

“nach einer Regel” · [AA 3:126.01–16](https://www.korpora.org/Kant/aa03/126.html) · [AA 3:166.01–05](https://www.korpora.org/Kant/aa03/166.html) · [AA 3:169.25–35](https://www.korpora.org/Kant/aa03/169.html) · [AA 3:170.01–25](https://www.korpora.org/Kant/aa03/170.html)

看房屋和看船順流而下都有知覺先後。order 把事件的客觀次序與依規則的相繼相連。取掉這一步，保留 Q03、Q19 和其餘時間條件，Q04 仍能失敗。

Perceptions succeed each other both for the house and for the ship. The order premise connects objective succession with a rule. Delete it and even Q03, Q19 and the other temporal clauses allow Q04 to fail.

`∀x [Ch(x) → Caus(x)]`

[`Q19`](../lean/KantActivity.lean#L351) + [`D1`](../lean/KantActivity.lean#L147) + [`D2`](../lean/KantActivity.lean#L150) + [`A2`](../lean/KantActivity.lean#L120) + [`T2`](../lean/KantActivity.lean#L135) + [`T3`](../lean/KantActivity.lean#L138) + [`C1`](../lean/KantActivity.lean#L159) + [`TimeLinks.objChange`](../lean/KantTree.lean#L203) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.bearer`](../lean/KantTree.lean#L208) + [`TimeLinks.order`](../lean/KantTree.lean#L209) + [`TimeLinks.cause`](../lean/KantTree.lean#L210) + [`D4`](../lean/KantActivity.lean#L156) + [`TimeLinks.causal`](../lean/KantTree.lean#L211)

[按表推導 · Listed inputs](Routes.lean#L75) · [`Critiques.succession`](../lean/Critiques.lean#L85)

## III. Analogie

**Simultaneity · 同時性** · A211–213/B256–259 · Paper §2

“am Monde” · [AA 3:180](https://www.korpora.org/Kant/aa03/180.html) · [AA 3:181.03–27](https://www.korpora.org/Kant/aa03/181.html) · [AA 3:182.01–16](https://www.korpora.org/Kant/aa03/182.html)

先看月球或先看地球是可倒轉的知覺次序。together 按要求客觀同時的空間實體理解，interact 才引入相互作用的判斷機能。

One can perceive the moon or the earth first. The input concerns objective coexistence of spatial substances. The interaction premise supplies the relevant function of judgment.

`∀x [Together(x) → Reciprocal(x)]`

[`D1`](../lean/KantActivity.lean#L147) + [`D2`](../lean/KantActivity.lean#L150) + [`A2`](../lean/KantActivity.lean#L120) + [`T2`](../lean/KantActivity.lean#L135) + [`T3`](../lean/KantActivity.lean#L138) + [`TimeLinks.coexists`](../lean/KantTree.lean#L212) + [`TimeLinks.general`](../lean/KantTree.lean#L204) + [`TimeLinks.interact`](../lean/KantTree.lean#L213) + [`D4`](../lean/KantActivity.lean#L156) + [`TimeLinks.community`](../lean/KantTree.lean#L214)

[按表推導 · Listed inputs](Routes.lean#L100) · [`Critiques.simultaneity`](../lean/Critiques.lean#L95)

## Q05

**Regress in the series of conditions · 條件系列的回溯** · A307/B364 · A508–509/B536–537 · Paper §2

“regulatives Princip” · [AA 3:242.26–35](https://www.korpora.org/Kant/aa03/242.html) · [AA 3:243.01–08](https://www.korpora.org/Kant/aa03/243.html) · [AA 3:349.18–24](https://www.korpora.org/Kant/aa03/349.html)

A3 記錄理性對條件總體的要求。R1 給回溯以方向，不能把要求繼續追問改寫成條件全系列已經給定。

A3 expresses reason’s demand for totality. R1 directs the regress. A demand to continue does not give the complete series.

`∀b [Cond(b) → Next(b)]`

[`A3`](../lean/KantActivity.lean#L123) + [`R1`](../lean/KantActivity.lean#L168)

[按表推導 · Listed inputs](Routes.lean#L120) · [`Critiques.regress`](../lean/Critiques.lean#L102)

## Q06

**Practical reality of freedom · 自由的實踐實在性** · KpV §§5–7 · Paper §3

“Factum der Vernunft” · [AA 5:30.27–39](https://www.korpora.org/Kant/aa05/030.html) · [AA 5:31.07–13](https://www.korpora.org/Kant/aa05/031.html) · [AA 5:31.24–37](https://www.korpora.org/Kant/aa05/031.html) · [AA 5:28.31–38](https://www.korpora.org/Kant/aa05/028.html) · [AA 5:29.01–09](https://www.korpora.org/Kant/aa05/029.html) · [AA 5:47.21–30](https://www.korpora.org/Kant/aa05/047.html)

§5 先提出條件問題。§7 的法則意識才給出實踐的出發點。P2 把獨立於感性因果性的論證壓成一個條件句。知道能拒絕作偽證，仍不能預告會怎樣做。

The conditional problem in §5 precedes the practical starting point in §7. P2 compresses the argument about independence from sensible causation. Acknowledging that one can refuse false testimony does not predict conduct.

`Free`

[`P0`](../lean/KantActivity.lean#L171) + [`P1`](../lean/KantActivity.lean#L174) + [`P2`](../lean/KantActivity.lean#L177)

[按表推導 · Listed inputs](Routes.lean#L127) · [`Critiques.freedom`](../lean/Critiques.lean#L143)

## Q07K

**Autonomy and universal legislation · 自律與普遍立法** · KpV §§4, 6–8 · Paper §3

“dennoch bestimmbar” · [AA 5:27.07–19](https://korpora.org/Kant/aa05/027.html) · [AA 5:29.12–22](https://www.korpora.org/Kant/aa05/029.html) · [AA 5:30.38–39](https://www.korpora.org/Kant/aa05/030.html) · [AA 5:33.08–21](https://www.korpora.org/Kant/aa05/033.html)

F3 保留自由意志仍可由法則規定。F4 要求質料和形式已窮盡可能的法則根據。F5 才把形式規定讀成意志自己的立法。P3 所得的普遍立法要求在 §7 已曾出現。

F3 retains determinability by law. F4 relies on an exhaustive division of grounds. F5 reads determination by form as self-legislation. P3 recovers a requirement already present in §7.

`Aut ∧ Test`

[`Q06`](../lean/KantActivity.lean#L312) + [`F3`](../lean/KantActivity.lean#L186) + [`F4`](../lean/KantActivity.lean#L189) + [`F5`](../lean/KantActivity.lean#L192) + [`P3`](../lean/KantActivity.lean#L195)

[按表推導 · Listed inputs](Routes.lean#L135) · [`Critiques.autonomyKpV`](../lean/Critiques.lean#L147)

## Q07G

**Autonomy and universal legislation · 自律與普遍立法** · GMS III · Paper §3

“sich selbst ein Gesetz” · [AA 4:446.07–25](https://www.korpora.org/Kant/aa04/446.html) · [AA 4:447.01–10](https://www.korpora.org/Kant/aa04/447.html)

《奠基》從作為因果性的意志說起。F2 把不由外來原因決定的合法則性讀成自律。與第二批判共用的是假定自由後的起點，P0–P2 不屬於這段分析。

The Groundwork starts with the will as causality. F2 interprets lawfulness independent of alien causes as autonomy. The comparison starts with freedom assumed. P0–P2 do not occur in this analysis.

`Aut ∧ Test`

[`Q06`](../lean/KantActivity.lean#L312) + [`F1`](../lean/KantActivity.lean#L180) + [`F2`](../lean/KantActivity.lean#L183) + [`P3`](../lean/KantActivity.lean#L195)

[按表推導 · Listed inputs](Routes.lean#L149) · [`Critiques.autonomy`](../lean/Critiques.lean#L154)

## Q11

**Duty to promote the highest good · 促進最高善的義務** · KpV Dialectic II · RGV Preface · Paper §3

“das ganze Object” · [AA 6:4.11–20](https://www.korpora.org/Kant/aa06/004.html) · [AA 6:5.01–21](https://www.korpora.org/Kant/aa06/005.html) · [AA 5:110.01–12](https://www.korpora.org/Kant/aa05/110.html) · [AA 5:119.11–18](https://www.korpora.org/Kant/aa05/119.html)

G1 合讀兩部書。人須為行動設目的，最高善是受法則規定的意志的整個對象。單從普遍立法的形式推不出這項義務。

G1 combines texts on finite agents who must set ends and the whole object of a will determined by law. Universal legislation by itself does not supply this duty.

`Fin → Duty`

[`Q07`](../lean/KantActivity.lean#L315) + [`G1`](../lean/KantActivity.lean#L222)

[按表推導 · Listed inputs](Routes.lean#L161) · [`Critiques.highestGood`](../lean/Critiques.lean#L160)

## Q12

**Immortality and God · 靈魂不朽與上帝存在** · KpV Dialectic II, IV–V · Paper §3

“Unsterblichkeit der Seele” · [AA 5:119.11–18](https://www.korpora.org/Kant/aa05/119.html) · [AA 5:122.04–23](https://www.korpora.org/Kant/aa05/122.html) · [AA 5:124.07–21](https://www.korpora.org/Kant/aa05/124.html) · [AA 5:125.07–33](https://www.korpora.org/Kant/aa05/125.html)

G2 加入促進最高善須能設想其可能。由完全相合經無盡進展到不朽，由德福相稱經充分原因到上帝。兩項都按實踐懸設理解。自由另見 Q06。

G2 adds the practical possibility of the highest good. Progress leads to immortality. The proportion of happiness to virtue leads to a suitable cause. Both are practical postulates. Freedom has a separate entry.

`Fin → Imm ∧ God`

[`Q11`](../lean/KantActivity.lean#L327) + [`G2`](../lean/KantActivity.lean#L225) + [`G3`](../lean/KantActivity.lean#L228) + [`G4`](../lean/KantActivity.lean#L231) + [`G5`](../lean/KantActivity.lean#L234) + [`G6`](../lean/KantActivity.lean#L237) + [`G7`](../lean/KantActivity.lean#L240)

[按表推導 · Listed inputs](Routes.lean#L168) · [`Critiques.postulates`](../lean/Critiques.lean#L174)

## Q21

**Duties as divine commands · 義務作為神的命令** · KpV Dialectic II · RGV IV · Paper §3

“göttlicher Gebote” · [AA 5:129.16–30](https://www.korpora.org/kant/aa05/129.html) · [AA 6:153.28–29](https://www.korpora.org/Kant/aa06/153.html)

G8 以已成立的義務為前提。這條推導用到上帝的懸設，未用不朽的支線。若把神命當成約束力的來源，便顛倒了原文的理由次序。

G8 presupposes obligations already binding. The proof uses the postulate of God without the immortality branch. Deriving obligation from a divine command would reverse the order.

`Fin → Divine`

[`Q07`](../lean/KantActivity.lean#L315) + [`Q11`](../lean/KantActivity.lean#L327) + [`G2`](../lean/KantActivity.lean#L225) + [`G3`](../lean/KantActivity.lean#L228) + [`G6`](../lean/KantActivity.lean#L237) + [`G7`](../lean/KantActivity.lean#L240) + [`G8`](../lean/KantActivity.lean#L294)

[按表推導 · Listed inputs](Routes.lean#L183) · [`Critiques.religion`](../lean/Critiques.lean#L181)

## Q08

**Humanity as an end in itself · 人性作為目的自身** · GMS II · Paper §3

“niemals bloß als Mittel” · [AA 4:428](https://www.korpora.org/Kant/aa04/428.html) · [AA 4:429.02–12](https://www.korpora.org/Kant/aa04/429.html)

H2 從共同的理性根據和普遍立法過渡到客觀目的。公式只量化他人，原文亦及自身。H3 排除僅當手段，沒有替具體行動建立因果模型。

H2 moves from a shared rational ground to an objective end under universal legislation. The formula covers others, while Kant includes oneself. H3 supplies no causal test for a particular act.

`∀y [Other(y) → Respect(y)]`

[`Q07`](../lean/KantActivity.lean#L315) + [`H1`](../lean/KantActivity.lean#L198) + [`H2`](../lean/KantActivity.lean#L201) + [`H3`](../lean/KantActivity.lean#L204)

[按表推導 · Listed inputs](Routes.lean#L195) · [`Critiques.humanity`](../lean/Critiques.lean#L216)

## Q09

**Right and coercion · 法權與強制權能** · MS, Rechtslehre §§C–D · Paper §3

“Hindernisses der Freiheit” · [AA 6:230](https://www.korpora.org/Kant/aa06/230.html) · [AA 6:231.26–32](https://www.korpora.org/Kant/aa06/231.html)

先限定不法地妨礙外在自由的行為，再看抵抗該妨礙是否與普遍自由相容。resistWrong 已包含適當反制的限制。

The inference presupposes a wrongful hindrance of external freedom. The interpretation of resistWrong limits it to appropriate counteraction.

`∀a [Resist(a) → Right(a)]`

[`L1`](../lean/KantActivity.lean#L207) + [`L2`](../lean/KantActivity.lean#L210) + [`L3`](../lean/KantActivity.lean#L213)

[按表推導 · Listed inputs](Routes.lean#L204) · [`Critiques.right`](../lean/Critiques.lean#L220)

## Q10

**Duty to enter a civil condition · 進入公民狀態的義務** · MS, Rechtslehre §44 · Paper §3

“bürgerlichen Zustand” · [AA 6:312.04–21](https://korpora.org/Kant/aa06/312.html)

L4 處理無法避免共處時各自的判斷不能公共裁決。L5 包含應當進入法權狀態這個規範判斷。

L4 concerns unilateral judgment where coexistence cannot be avoided. L5 carries the normative requirement of entering a civil condition.

`∀v [Priv(v) → Civil(v)]`

[`L4`](../lean/KantActivity.lean#L216) + [`L5`](../lean/KantActivity.lean#L219)

[按表推導 · Listed inputs](Routes.lean#L212) · [`Critiques.right`](../lean/Critiques.lean#L220)

## Q13

**Formal purposiveness of nature · 自然的形式合目的性** · KU Introduction IV–V · Paper §4

“weder der Natur ein Gesetz” · [AA 5:179.19–26](https://www.korpora.org/Kant/aa05/179.html) · [AA 5:185.14–22](https://www.korpora.org/Kant/aa05/185.html) · [AA 5:186.11–16](https://www.korpora.org/Kant/aa05/186.html)

只給出特殊時，反思判斷力尋求普遍者。J2 以合目的性為反思的預設，不能從中推出自然實際上已被整理成完整系統。

Given particulars, reflective judgment seeks a universal. J2 is a presupposition for reflection. It does not assert that nature has been classified exhaustively.

`∀l [R(l) → Z(l)]`

[`J1`](../lean/KantActivity.lean#L243) + [`J2`](../lean/KantActivity.lean#L246)

[按表推導 · Listed inputs](Routes.lean#L219) · [`Critiques.purposiveness`](../lean/Critiques.lean#L247)

## Q14

**Universal validity of taste · 鑑賞判斷的普遍有效性** · KU §§21, 38 · Paper §4

“subjectiven Bedingungen” · [AA 5:239.03–10](https://www.korpora.org/Kant/aa05/239.html) · [AA 5:290.17–24](https://www.korpora.org/Kant/aa05/290.html) · [AA 5:291.03–10](https://www.korpora.org/Kant/aa05/291.html)

J4 在純粹鑑賞的解釋中預設正確涵攝，所得是要求贊同的資格。它沒有保證每個人都會贊同，也未表達道德情感的易感性。

J4 puts correct subsumption into the interpretation of pure taste. It yields a claim to assent. Actual agreement and receptivity to moral feeling remain separate questions.

`∀t [Taste(t) ∧ Comm → Claim(t)]`

[`J3`](../lean/KantActivity.lean#L249) + [`J4`](../lean/KantActivity.lean#L252)

[按表推導 · Listed inputs](Routes.lean#L226) · [`Critiques.taste`](../lean/Critiques.lean#L250)

## Q20

**Genius and fine art · 天才與美的藝術** · KU §46 · Paper §4

“Naturgabe” · [AA 5:307.11–32](https://www.korpora.org/Kant/aa05/307.html) · [AA 5:308.01–16](https://www.korpora.org/Kant/aa05/308.html)

缺少可保證美的製作規程仍容許技法。K2 濃縮了自然經主體的稟賦給藝術以規則的論證。

The absence of a recipe guaranteeing beauty is compatible with technique. K2 compresses the appeal to nature giving art its rule through the agent’s gift.

`∀h [Art(h) → Genius(h)]`

[`K1`](../lean/KantActivity.lean#L288) + [`K2`](../lean/KantActivity.lean#L291)

[按表推導 · Listed inputs](Routes.lean#L233) · [`Critiques.genius`](../lean/Critiques.lean#L253)

## Q15

**Organisms and natural ends · 有機體與自然目的** · KU §§65–66 · Paper §4

“sich selbst organisirendes Wesen” · [AA 5:373.05–25](https://www.korpora.org/Kant/aa05/373.html) · [AA 5:374.04–21](https://www.korpora.org/Kant/aa05/374.html) · [AA 5:375.17–28](https://www.korpora.org/Kant/aa05/375.html) · [AA 5:376.11–23](https://www.korpora.org/Kant/aa05/376.html)

wholeDepends 指部分的存在與形式依賴整體。各部分還須相互生成，單有傳動的鐘錶不夠。naturalEnd 表達反思時的判斷。

The field wholeDepends means parts depend on the whole for existence and form. Mutual production goes beyond transmitting motion in a watch. The conclusion is a reflective judgment.

`∀o [Org(o) → End(o)]`

[`J5`](../lean/KantActivity.lean#L255) + [`J6`](../lean/KantActivity.lean#L258)

[按表推導 · Listed inputs](Routes.lean#L240) · [`Critiques.naturalEnd`](../lean/Critiques.lean#L256)

## Q16

**Transition from nature to freedom · 從自然到自由的過渡** · KU Introduction II, IX · Paper §4

“eben demselben” · [AA 5:176.05–09](https://www.korpora.org/Kant/aa05/176.html) · [AA 5:195.13–29](https://www.korpora.org/Kant/aa05/195.html) · [AA 5:196.01–22](https://www.korpora.org/Kant/aa05/196.html) · [AA 5:197.06–15](https://www.korpora.org/Kant/aa05/197.html)

Q07 只用到普遍立法一項。Q13 須另有根據。從同一基底的可規定性與實踐規定到過渡仍靠 link。將每一探究與每一道德目的配對也是模型的取捨。

Only the universal test in Q07 is used. Q13 needs its own grounds. The two attributions to one substratum still require link for transition. Pairing every inquiry with every moral end is an additional modeling choice.

`∀l∀e [R(l) ∧ Aim(e) → Pass(l,e)]`

[`Q07`](../lean/KantActivity.lean#L315) + [`Q13`](../lean/KantActivity.lean#L333) + [`M1`](../lean/KantActivity.lean#L261) + [`M2`](../lean/KantActivity.lean#L264) + [`Passage.limit`](../lean/KantTree.lean#L262) + [`Passage.openTo`](../lean/KantTree.lean#L263) + [`Passage.same`](../lean/KantTree.lean#L264) + [`Passage.link`](../lean/KantTree.lean#L265)

[按表推導 · Listed inputs](Routes.lean#L247) · [`Critiques.transition`](../lean/Critiques.lean#L269)
