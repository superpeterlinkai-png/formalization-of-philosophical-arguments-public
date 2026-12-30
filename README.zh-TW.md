# 哲學原典形式化

[简体中文](README.md)　·　[English](README.en.md)

十四篇文章沿著原典追蹤同一論證在不同著作中的展開和修訂，另收康德、馬克思兩個專題。各篇把原文出處、中文解讀、邏輯式和 Lean 4 證明放在一起。篇首的推導圖標出後文實際用到的前文結論。

**[跨著作聯讀目錄](corpus/synthesis/README.md)**　·　[離線讀本](corpus/synthesis/Reader.html)

## 著作與論證

點選書名閱讀論證，首欄連到作者專文或原典資料。離線閱讀時，下載 `Reader.html`，用瀏覽器開啟即可。

### 亞里斯多德至黑格爾

| 作者或注家 | 著作 | 論證主線 |
| --- | --- | --- |
| [亞里斯多德](corpus/systems/Aristotle.md) | [《倫理學》《論靈魂》《政治學》等](corpus/synthesis/Aristotle.md) | 目的與審議、沉思的生活與公民的養成 |
| [笛卡兒](corpus/systems/Descartes.md) | [《沉思集》《哲學原理》《論靈魂的激情》等](corpus/synthesis/Descartes.md) | 判斷的根據、心身結合與意志的運用 |
| [斯賓諾莎](corpus/systems/Spinoza.md) | [《倫理學》《神學政治論》《政治論》](corpus/synthesis/Spinoza.md) | 自存的努力、共同的善與公民生活 |
| [萊布尼茲](corpus/systems/Leibniz.md) | [《單子論》《形而上學談》《新體系》等](corpus/synthesis/Leibniz.md) | 個體概念、世界的選擇、身心相應與上帝之城 |
| [休謨](corpus/systems/Hume.md) | [《人類理解研究》《人性論》《道德原則研究》](corpus/synthesis/Hume.md) | 因果推斷、行動的動機與正義規則的形成 |
| [黑格爾](corpus/systems/Hegel.md) | [《精神現象學》《邏輯學》《法哲學原理》《百科全書》](corpus/synthesis/Hegel.md) | 意識的經驗、科學的開端與體系中的中介 |

### 弗雷格至卡爾納普

| 作者或注家 | 著作 | 論證主線 |
| --- | --- | --- |
| [弗雷格](corpus/systems/Frege.md) | [《概念文字》《算術基礎》《函數與概念》等](corpus/synthesis/Frege.md) | 沿關係傳遞的性質、數與真值 |
| [胡塞爾](corpus/systems/Husserl.md) | [《觀念》第一卷、《邏輯研究》第六研究](corpus/synthesis/Husserl.md) | 同一對象的顯現、意指的充實與充分給予 |
| [羅素](corpus/systems/Russell.md) | [《數學哲學導論》《論指稱》《數學原理》](corpus/synthesis/Russell.md) | 計數、進列、摹狀詞與類名的消去 |
| [維根斯坦](corpus/systems/Wittgenstein.md) | [《邏輯哲學論》《論邏輯形式的幾點意見》《哲學研究》](corpus/synthesis/Wittgenstein.md) | 圖的配屬、真值表與顏色記號的用法 |
| [卡爾納普](corpus/systems/Carnap.md) | [《世界的邏輯構造》《可檢驗性與意義》](corpus/synthesis/Carnap.md) | 色體的構造、定義與有條件的還原 |

### 中國哲學

| 作者或注家 | 著作 | 論證主線 |
| --- | --- | --- |
| [王弼](catalog/texts/Daodejing.md) | [《道德經》及王弼注、《老子指略》](corpus/synthesis/Daodejing.md) | 生養與玄德、知常與守母 |
| [孔子、弟子與朱熹](catalog/texts/Analects.md) | [《論語》與朱熹《四書章句集注》](corpus/synthesis/Analects.md) | 時習、推己、正名與絜矩 |
| [周敦頤、張載、朱熹、王守仁](catalog/texts/SongMing.md) | [《通書》《正蒙》《大學章句》《大學問》等](corpus/synthesis/SongMing.md) | 主靜、知化、格物致知與知行 |

### 康德與馬克思專題

| 作者或注家 | 著作 | 論證主線 |
| --- | --- | --- |
| [康德](corpus/systems/Kant.md) | [三大批判](corpus/synthesis/Kant.md) | 經驗的條件、自由的實踐實在性與自然的合目的性 |
| [馬克思](corpus/systems/Marx.md) | [《資本論》第一卷](corpus/synthesis/Marx.md) | 價值的表現與增殖、剩餘價值的積累和資本關係的再生產 |

## 專題與論文

| 項目 | 內容 | 查閱 |
| --- | --- | --- |
| [哲學論證的三種表述](corpus/paper/Philosophical_Arguments_56.pdf) | 56 組原典解讀、邏輯公式和 Lean 證明 | [逐條對讀](corpus/READINGS.md) |
| [康德三大批判中的系統統一](studies/kant/README.md) | 21 個命題的德文出處、推導及所用前提 | [中文論文](studies/kant/preprints/kant-unity-zh.pdf) · [證明索引](studies/kant/correspondence/Index.md) |
| [記錄與判斷的可恢復性](corpus/paper/Recoverability.pdf) | 從給定記錄恢復一項判斷所需的資訊 | [證明](corpus/Recoverability.lean) |

## 全庫資料與索引

[全庫目錄](catalog/GUIDE.md) · [作者專文](corpus/systems/README.md) · [中國哲學三章](catalog/CHINESE.md) · [按編號查閱](corpus/notes/README.md)

[全庫檢索讀本](corpus/systems/Reader.zip)收錄 4,970 條編號命題。解壓縮後用瀏覽器開啟其中的 `Reader.html`，可按編號、詞句或定理名搜尋。

[原典與版本](catalog/SOURCES.md) · [論證關係](catalog/STRUCTURE.md) · [回譯與語義核對](corpus/SEMANTICS.md) · [修訂記錄](corpus/REVISIONS.md)  
[Lean 專案](corpus/README.md) · [資料庫](catalog/README.md) · [重現檢查](catalog/GUIDE.md#本地核验) · [AI 使用與引用](catalog/ABOUT.md)

[拒絕 Anthropic 擷取和使用資料](ANTHROPIC-OPT-OUT.md)
