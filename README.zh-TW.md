# 哲學原典形式化

[简体中文](README.md)　·　[English](README.en.md)

從原典中的一段論證出發，列明它的前提、推理和結論。每條記錄把原文出處、中文解讀、邏輯公式和 Lean 4 證明放在一起，標明形式化時補入的條件。

**[全庫目錄](catalog/GUIDE.md)**　·　[按編號查閱](corpus/notes/README.md)　·　[下載離線讀本](corpus/systems/Reader.zip)

## 作者與原典

[十七位哲學家的著作與論證](corpus/systems/README.md)按作者成篇。各篇附原文、公式與證明的逐項對讀。

[亞里斯多德](corpus/systems/Aristotle.md) · [笛卡兒](corpus/systems/Descartes.md) · [斯賓諾莎](corpus/systems/Spinoza.md) · [萊布尼茲](corpus/systems/Leibniz.md) · [休謨](corpus/systems/Hume.md)  
[康德](corpus/systems/Kant.md) · [黑格爾](corpus/systems/Hegel.md) · [馬克思](corpus/systems/Marx.md)  
[弗雷格](corpus/systems/Frege.md) · [胡塞爾](corpus/systems/Husserl.md) · [羅素](corpus/systems/Russell.md) · [維根斯坦](corpus/systems/Wittgenstein.md) · [卡爾納普](corpus/systems/Carnap.md)  
[麥克法蘭](corpus/systems/MacFarlane.md) · [布蘭頓](corpus/systems/Brandom.md) · [維勒曼](corpus/systems/Velleman.md) · [韋瑟森](corpus/systems/Weatherson.md)

[中國哲學三章](catalog/CHINESE.md)按原書篇章編排，收錄[《道德經》與王弼注](catalog/texts/Daodejing.md)、[《論語》](catalog/texts/Analects.md)和[宋明理學](catalog/texts/SongMing.md)。宋明部分收周敦頤、張載、朱熹和王守仁。

## 專題與論文

| 項目 | 內容 | 查閱 |
| --- | --- | --- |
| [哲學論證的三種表述](corpus/paper/Philosophical_Arguments_56.pdf) | 56 組原典解讀、邏輯公式和 Lean 證明 | [逐條對讀](corpus/READINGS.md) |
| [康德三大批判中的系統統一](studies/kant/README.md) | 21 個命題的德文出處、推導及所用前提 | [中文論文](studies/kant/preprints/kant-unity-zh.pdf) · [證明索引](studies/kant/correspondence/Index.md) |
| [記錄與判斷的可恢復性](corpus/paper/Recoverability.pdf) | 從給定記錄恢復一項判斷所需的資訊 | [證明](corpus/Recoverability.lean) |

## 查閱與核驗

離線讀本收錄 **4,970 條**編號命題。解壓縮後用瀏覽器開啟 `Reader.html`，可按編號、詞句或定理名搜尋。

[原典與版本](catalog/SOURCES.md) · [論證關係](catalog/STRUCTURE.md) · [回譯與語義核對](corpus/SEMANTICS.md) · [修訂記錄](corpus/REVISIONS.md)  
[Lean 專案](corpus/README.md) · [資料庫](catalog/README.md) · [重現檢查](catalog/GUIDE.md#本地核验) · [AI 使用與引用](catalog/ABOUT.md)
