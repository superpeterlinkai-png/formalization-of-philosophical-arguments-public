# 哲學原典形式化

[English](README.md) · **繁體中文**

## 中國哲學 · Chinese philosophy

**[中國哲學導讀](catalog/CHINESE.md)** · [原典版本與篇章定位](catalog/SOURCES.md#chinese-texts) · [論證索引](catalog/INDEX.md)

233 條選例逐一對照原典、形式邏輯、中文回譯與 Lean 4 證明。展開每條末尾的完整證明，即可回查所用的前提。

| 原典與作者 | 選錄範圍 | Lean 4 |
| --- | --- | --- |
| 老子 · [《道德經》](catalog/texts/Daodejing.md) | 王弼本 81 章，經文與注文共 101 條 | [Daodejing.lean](corpus/chapters/Daodejing.lean) |
| 孔子及弟子 · [《論語》](catalog/texts/Analects.md) | 20 篇 75 章，共 76 條。〈學而〉與〈為政〉逐章對讀 | [Analects.lean](corpus/chapters/Analects.lean) |
| [宋明理學](catalog/texts/SongMing.md) | 56 條 · [周敦頤](catalog/texts/SongMing.md#smr-001) · [張載](catalog/texts/SongMing.md#smr-009) · [朱熹](catalog/texts/SongMing.md#smr-016) · [王守仁（王陽明）](catalog/texts/SongMing.md#smr-026) | [SongMing.lean](corpus/chapters/SongMing.lean) |

**選讀**　[萬物生於有，有生於無](catalog/texts/Daodejing.md#ddj-040) · [孔子論正名](catalog/texts/Analects.md#lyu-025) · [朱熹論窮理與豁然貫通](catalog/texts/SongMing.md#smr-022) · [王陽明答徐愛論知孝](catalog/texts/SongMing.md#smr-027)

## 專案概覽

[十七位哲學家的著作與論證](corpus/systems/README.md) · [4,737 條逐條核讀](corpus/notes/README.md) · [離線讀本](corpus/systems/Reader.zip) · [4,737 條回譯評閱](corpus/NUMBERED_REVIEW.md) · [讀本回譯評閱](corpus/READER_REVIEW.md)

十七篇中文長文從著作裡的例子、術語和推理，追索各時期的思想。例如[維根斯坦](corpus/systems/Wittgenstein.md)一篇從早期書評讀到後期筆記，[馬克思](corpus/systems/Marx.md)一篇逐步核算工時、工資與價格。文中的 548 項重構可逐項對讀原典、中文解釋、符號式、回譯和 Lean 證明。另有 4,391 條基礎定理和七章 346 條命題的逐條核讀。離線讀本同收[中國哲學三章](catalog/CHINESE.md)的 233 條。解壓縮後以瀏覽器開啟 `Reader.html`，可按編號、原句或定理名查閱全部 4,970 條、各篇正文與補充證明。

[原文、回譯與 Lean 對讀](corpus/SEMANTICS.md) · 56 個案例中，修訂前有 55 個在原樣回譯的評閱中均獲判一致。這項同模型盲測只比較中文回譯和符號式。

主專案用形式邏輯與 Lean 4 重構不同哲學著作中的論證。讀者可以對照原典，檢視重構時選取的前提，並核驗從這些前提可以推出哪些結論。

[4,391 條聲明的核對範圍](corpus/REVIEW.md) · [五十六段原文的論證與模型](corpus/READINGS.md) · [按原文補寫的證明](corpus/Passages.lean) · [黑格爾四書](corpus/HEGEL.md) · [康德三部批判](corpus/KANT.md) · [邏輯與語言](corpus/LANGUAGE.md)

## 從這裡開始

- **[認識主專案](corpus/README.md)**，或按作者與著作查閱[完整論證索引](catalog/INDEX.md)。
- **[休謨的例子「缺失的藍色」（HUM-004）](catalog/texts/Hume.md#hum-004)**。一個人從未見過某一種藍色，卻能在想像中補出這種顏色。在這份 [Lean 證明](corpus/chapters/Hume.lean#L52-L61)中，這一例便足以推翻「每個簡單顏色觀念都摹自先前見過的相應色調」的全稱命題。要證明這是唯一的例外，還需要另一項前提（`rest`）。
- **[核驗結果](#驗證)**。在儲存庫根目錄執行 `make check`，也可分別核驗兩項研究。
- **[《康德三大批判中的系統統一》](studies/kant/README.md)** 是從主專案衍生的獨立研究，附英文修訂稿、中德文修訂版與原文及 Lean 證明的對照。

## 主專案：哲學原典形式化

[斯賓諾莎](catalog/texts/Spinoza.md) · [笛卡爾](catalog/texts/Descartes.md) · [馬克思](catalog/texts/Marx.md) · [亞里士多德](catalog/texts/Aristotle.md) · [《倫理學》五部](catalog/ETHICA.md)

[萊布尼茨](catalog/texts/Leibniz.md) · [大衛・休謨](catalog/texts/Hume.md) · [胡塞爾](catalog/texts/Husserl.md) · [原有選例](catalog/texts/Corpus.md) · [原典版本](catalog/SOURCES.md)

[論證索引](catalog/INDEX.md)收錄主專案 635 條選例，可對讀原典、形式邏輯與 Lean 4 聲明。[論證結構圖](catalog/STRUCTURE.md)分列原典中的問題脈絡與證明之間的依賴。其中十個專章共 579 條，逐一比對公式與定理類型。

[《倫理學》逐條對照](catalog/ETHICA.md)收錄五部 259 條命題與 111 條基礎條目，依拉丁文定位，給出形式表達與 Lean 定義。[斯賓諾莎專章](catalog/texts/Spinoza.md)另列 134 項選定的條件推導、模型與反例。[命題檢驗](catalog/ETHICA.md#tests-of-the-displayed-formulae)標出哪些結果在所列前提下推出該條公式，哪些是由此引出的推論，哪些是檢驗前提是否充分的反模型。這些檢驗另計。

基礎版從 15 部著作重構論證，包含 17 個 Lean 模組、4,391 個基礎定理。選集 [*Philosophical Arguments in Three Forms*](corpus/paper/Philosophical_Arguments_56.pdf) 從資料庫選出 56 個案例，並列原典解讀、形式邏輯和 Lean 證明。從[論證索引](catalog/INDEX.md)可直接找到各案例的原典位置與證明。索引的 **C01–C56** 是原典選集，**Q01–Q21** 是下方康德專論的命題，兩套編號各自獨立。

[讀 56 個案例](corpus/paper/Philosophical_Arguments_56.pdf) · [瀏覽 Lean 原始碼](corpus/PhilosophyLean) · [建立與查詢資料庫](catalog/README.md) · [新增章節](catalog/chapters/README.md) · [編輯說明](corpus/EDITORIAL.md)

### What a Record Leaves Open

*可復原性與哲學論證的解讀*

[英文論文](corpus/paper/Recoverability.pdf) · [LaTeX 原始碼](corpus/paper/Recoverability.tex) · [Lean 證明](corpus/Recoverability.lean) · [證明清單](corpus/research.csv)

維根斯坦在《邏輯哲學論》4.0141 藉讀譜、播放與記譜說明投射規則。本文接著考察辨認作品、寫出可演奏的譜，以及辨認當時所用譜本各自需要的資料。這篇論文考察觀察結果必須保留哪些差異，才能確定某個判斷是否成立，並用黑格爾的承認方向與韋勒曼（J. David Velleman）的傾向習得作為例子。附帶的 Lean 模組有 37 項宣告。

## 衍生專論：康德三大批判中的系統統一

[英文修訂稿](studies/kant/preprints/kant-unity-en.pdf) · [LaTeX 原始碼](studies/kant/paper/en/main.tex) · [論文與證明原始碼包](studies/kant/preprints/kant-unity-en-source.zip)

同樣得出自律的結論，從自由到自律的理由是否也保留了下來？英文修訂稿第七節說明什麼樣的解釋會使這些理由在重構中消失。[原文與證明對照索引](studies/kant/correspondence/Index.md)按命題列出德文原頁、形式邏輯的表述與 Lean 證明。[對讀說明](studies/kant/correspondence/README.md)從康德的例子檢驗不同讀法會改變哪些推論。

[專論與證明](studies/kant/README.md) · [繁體中文前版](studies/kant/preprints/kant-unity-zh.pdf)（[原始碼](studies/kant/paper/zh/main.tex)）· [德文前版](studies/kant/preprints/kant-unity-de.pdf)（[原始碼](studies/kant/paper/de/main.tex)）

## 驗證

需要 Lean 4.8.0（含 Lake）、Python 3.9 或更新版本、Make 和 POSIX shell。安裝好工具後，可以離線驗證。

~~~sh
make check
~~~

執行 `make kant` 可檢查康德專論所附的 261 項宣告、23 條推導、13 項文本檢驗與 13 項範圍檢驗，`make corpus` 可檢查 17 個基礎模組、十個專章、《倫理學》逐條對照及可復原性論文所附的證明，`make catalog` 可檢查閱讀索引。`make database` 會重建索引並在本機產生 SQLite 資料庫。主專案與康德專論可以分開建置。

## AI 使用聲明

這個專案的構想受到近期數學界的飛速進展啓發。我目前正利用 OpenAI 的 6.3 Astra 模型完成這些形式化工作，也用同樣的模型審核了做出來的成果。并且，我不認為自己從中審核錯誤的能力比這個模型強。而就目前的檢查結果來看，我認為這份工作可以發表。歡迎有興趣的讀者驗證證明、檢視對原典的解讀，或提出改進建議。

論文是未署名的工作稿。Lean 驗證的是結論能否從列出的前提推出；前提怎麼選、原典怎麼讀，仍可由讀者檢討。

## 學術使用與引用

歡迎學術閱讀、教學與獨立複核。引用或再利用時，請註明專案或論文名稱，指明所用的段落、條目或定理，並附上提交識別碼或指向該版本的永久連結。

> 《哲學原典形式化》，HUM-004，[定理 `oneMissingShade`，版本 `47032a6`](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/47032a64fc00015e47fbc3b3857fc4973075cbed/corpus/chapters/Hume.lean#L33-L41)。

本說明與正式授權條款分開，不另行授予商業使用或 AI 模型訓練的許可。使用第三方材料時，請查閱相關[原典版本](catalog/SOURCES.md)與譯本的使用條款。
