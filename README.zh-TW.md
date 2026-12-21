# 哲學原典形式化

[English](README.md) · **繁體中文**

主專案用形式邏輯與 Lean 4 重構不同哲學著作中的論證。讀者可以對照原典，檢視重構時選取的前提，並核驗從這些前提可以推出哪些結論。

## 從這裡開始

- **[認識主專案](corpus/README.md)**，或按作者與著作查閱[完整論證索引](catalog/INDEX.md)。
- **[休謨的例子「缺失的藍色」（HUM-004）](catalog/texts/Hume.md#hum-004)**。一個人從未見過某一種藍色，卻能在想像中補出這種顏色。在這份 [Lean 證明](corpus/chapters/Hume.lean#L33-L41)中，這一例便足以推翻「每個觀念都來自先前的感覺」的全稱命題。要證明這是唯一的例外，還需要另一項前提（`rest`）。
- **[核驗結果](#驗證)**。在儲存庫根目錄執行 `make check`，也可分別核驗兩項研究。
- **[《康德三大批判中的系統統一》](studies/kant/README.md)** 是從主專案衍生的獨立研究，可在此對讀中、英、德三版論文與所附的 Lean 證明。

## 主專案：哲學原典形式化

[斯賓諾莎](catalog/texts/Spinoza.md) · [笛卡爾](catalog/texts/Descartes.md) · [馬克思](catalog/texts/Marx.md) · [亞里士多德](catalog/texts/Aristotle.md) · [《倫理學》五部](catalog/ETHICA.md)

[萊布尼茨](catalog/texts/Leibniz.md) · [大衛・休謨](catalog/texts/Hume.md) · [胡塞爾](catalog/texts/Husserl.md) · [原有選例](catalog/texts/Corpus.md) · [原典版本](catalog/SOURCES.md)

[論證索引](catalog/INDEX.md)收錄主專案 402 條選例，可對讀原典、形式邏輯與 Lean 4 聲明。[論證結構圖](catalog/STRUCTURE.md)分列原典中的問題脈絡與證明之間的依賴。其中七個作者專章共 346 條，逐一比對公式與定理類型。

[《倫理學》逐條對照](catalog/ETHICA.md)收錄五部 259 條命題與 111 條基礎條目，依拉丁文定位，給出形式表達與 Lean 定義。[斯賓諾莎專章](catalog/texts/Spinoza.md)另列 134 項選定的條件推導、模型與反例。[命題檢驗](catalog/ETHICA.md#tests-of-the-displayed-formulae)標出哪些結果在所列前提下推出該條公式，哪些是由此引出的推論，哪些是檢驗前提是否充分的反模型。這些檢驗另計。

基礎版從 15 部著作重構論證，包含 17 個 Lean 模組、4,391 個基礎定理。選集 [*Philosophical Arguments in Three Forms*](corpus/paper/Philosophical_Arguments_56.pdf) 從資料庫選出 56 個案例，並列原典解讀、形式邏輯和 Lean 證明。從[論證索引](catalog/INDEX.md)可直接找到各案例的原典位置與證明。索引的 **C01–C56** 是原典選集，**Q01–Q21** 是下方康德專論的命題，兩套編號各自獨立。

[讀 56 個案例](corpus/paper/Philosophical_Arguments_56.pdf) · [瀏覽 Lean 原始碼](corpus/PhilosophyLean) · [建立與查詢資料庫](catalog/README.md) · [新增章節](catalog/chapters/README.md) · [編輯說明](corpus/EDITORIAL.md)

### What a Record Leaves Open

*可復原性與哲學論證的解讀*

[英文論文](corpus/paper/Recoverability.pdf) · [LaTeX 原始碼](corpus/paper/Recoverability.tex) · [Lean 證明](corpus/Recoverability.lean) · [證明清單](corpus/research.csv)

維根斯坦在《邏輯哲學論》4.0141 以唱片為例，讓我們區分從記錄復原一部作品和復原一份特定的樂譜。這篇論文考察觀察結果必須保留哪些差異，才能確定某個判斷是否成立，並用黑格爾的承認方向與韋勒曼（J. David Velleman）的傾向習得作為例子。附帶的 Lean 模組有 37 項宣告。

## 衍生專論：康德三大批判中的系統統一

這項專論從原典形式化計畫延伸出來，集中檢驗一個問題：能否用同一個主體活動原則，推出統覺的綜合統一、意志自律與反思判斷力的自身立法？專論有中、英、德三版及自己的 Lean 證明。

*對共同活動原則的形式檢驗*

| 版本 | 預印本 | LaTeX |
| --- | --- | --- |
| 繁體中文 | [康德三大批判中的系統統一](studies/kant/preprints/kant-unity-zh.pdf) | [原始碼](studies/kant/paper/zh/main.tex) |
| 英文 | [Systematic Unity in Kant’s Three Critiques](studies/kant/preprints/kant-unity-en.pdf) | [原始碼](studies/kant/paper/en/main.tex) |
| 德文 | [Systematische Einheit in Kants drei Kritiken](studies/kant/preprints/kant-unity-de.pdf) | [原始碼](studies/kant/paper/de/main.tex) |

這個方案要求每加入一項新要求，都不能破壞已滿足的要求。[雙狀態反模型](studies/kant/lean/Alternatives.lean) 表明，二十一項命題可以全都成立，而沒有任何一個狀態能同時滿足各項要求。[單狀態構造](studies/kant/lean/Article.lean) 則展示，在不限定如何解讀「活動」的情況下，建立共同狀態只需要很少的條件。

[專論與結果](studies/kant/README.md) · [三語命題表](studies/kant/lean/Formulas.csv) · [證明索引](studies/kant/lean/ProofIndex.csv) · [公理依賴](studies/kant/verification/lean-4.8.0.txt)

## 驗證

需要 Lean 4.8.0（含 Lake）、Python 3.9 或更新版本、Make 和 POSIX shell。安裝好工具後，可以離線驗證。

~~~sh
make check
~~~

執行 `make kant` 可檢查三語專論所附的 217 項宣告，`make corpus` 可檢查 17 個基礎模組、七個作者專章、《倫理學》逐條對照及可復原性論文所附的證明，`make catalog` 可檢查閱讀索引。`make database` 會重建索引並在本機產生 SQLite 資料庫。主專案與康德專論可以分開建置。

## AI 使用聲明

這個專案的構想受到近期數學界的飛速進展啓發。我目前正利用 OpenAI 的 6.3 Astra 模型完成這些形式化工作，也用同樣的模型審核了做出來的成果。并且，我不認為自己從中審核錯誤的能力比這個模型強。而就目前的檢查結果來看，我認為這份工作可以發表。歡迎有興趣的讀者驗證證明、檢視對原典的解讀，或提出改進建議。

論文是未署名的工作稿。Lean 驗證的是結論能否從列出的前提推出；前提怎麼選、原典怎麼讀，仍可由讀者檢討。

## 學術使用與引用

歡迎學術閱讀、教學與獨立複核。引用或再利用時，請註明專案或論文名稱，指明所用的段落、條目或定理，並附上提交識別碼或指向該版本的永久連結。

> 《哲學原典形式化》，HUM-004，[定理 `oneMissingShade`，版本 `47032a6`](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/47032a64fc00015e47fbc3b3857fc4973075cbed/corpus/chapters/Hume.lean#L33-L41)。

本說明與正式授權條款分開，不另行授予商業使用或 AI 模型訓練的許可。使用第三方材料時，請查閱相關[原典版本](catalog/SOURCES.md)與譯本的使用條款。
