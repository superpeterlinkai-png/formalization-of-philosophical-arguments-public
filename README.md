# 哲學原典形式化 / Formalizing Philosophical Texts

這是一個持續擴充的哲學原典論證資料庫。主專案把不同哲學著作中的論證轉寫成形式邏輯與 Lean，讓讀者對照原典解讀、所採用的前提，以及從這些前提可以推出的結論。**康德三大批判專論是由主專案延伸出的獨立研究，不是整個資料庫。**

This growing research project reconstructs arguments from philosophical texts in formal logic and Lean. The cross-text corpus is the main project. The study of Kant’s three Critiques is a standalone research offshoot.

| | 研究成果 / Project output | 入口 / Start here |
| --- | --- | --- |
| **主專案 / Main project** | **哲學原典形式化** / Philosophical argument corpus | [論證索引 / Argument index](catalog/INDEX.md) · [原典資料庫 / Corpus](corpus/README.md) |
| **衍生專論 / Research offshoot** | **康德三大批判中的系統統一** / Systematic Unity in Kant’s Three Critiques | [專論與證明 / Study and proofs](studies/kant/README.md) |

## 主專案：哲學原典形式化 / Main project: Philosophical argument corpus

資料庫從 15 部著作重構論證，包含 17 個 Lean 模組、4,391 個基礎定理。選集 [*Philosophical Arguments in Three Forms*](corpus/paper/Philosophical_Arguments_56.pdf) 從資料庫選出 56 個案例，並列原典解讀、形式邏輯和 Lean 證明。從[論證索引](catalog/INDEX.md)可直接找到各案例的原典位置與證明。索引的 **C01–C56** 是原典選集，**Q01–Q21** 是下方康德專論的命題，兩套編號各自獨立。

[讀 56 個案例 / Read the 56 cases](corpus/paper/Philosophical_Arguments_56.pdf) · [瀏覽 Lean 原始碼 / Browse Lean source](corpus/PhilosophyLean) · [建立與查詢資料庫 / Build and query the database](catalog/README.md) · [新增章節 / Add a chapter](catalog/chapters/README.md) · [編輯說明 / Editorial note](corpus/EDITORIAL.md)

### What a Record Leaves Open

*Recoverability and the Interpretation of Philosophical Arguments*

[English manuscript](corpus/paper/Recoverability.pdf) · [LaTeX](corpus/paper/Recoverability.tex) · [Lean proofs](corpus/Recoverability.lean) · [Proof inventory](corpus/research.csv)

Wittgenstein’s example of the gramophone record in *Tractatus* 4.0141 raises a distinction between recovering a work and recovering a particular score. This paper asks which differences an observation must preserve to settle a given judgment. Two applications concern the direction of recognition in Hegel and the acquisition of a disposition in Velleman. The accompanying Lean module contains 37 declarations.

## 衍生專論：康德三大批判中的系統統一 / Research offshoot: Kant’s Three Critiques

這項專論從原典形式化計畫延伸出來，集中檢驗一個問題：能否用同一個主體活動原則，推出統覺的綜合統一、意志自律與反思判斷力的自身立法？專論有中、英、德三版及自己的 Lean 證明，不是原典選集的另一個版本。

### Systematic Unity in Kant’s Three Critiques

*A Formal Test of a Common Principle of Activity*

| Edition | Preprint | LaTeX |
| --- | --- | --- |
| 繁體中文 | [康德三大批判中的系統統一](studies/kant/preprints/kant-unity-zh.pdf) | [原始碼](studies/kant/paper/zh/main.tex) |
| English | [Systematic Unity in Kant’s Three Critiques](studies/kant/preprints/kant-unity-en.pdf) | [Source](studies/kant/paper/en/main.tex) |
| Deutsch | [Systematische Einheit in Kants drei Kritiken](studies/kant/preprints/kant-unity-de.pdf) | [Quelltext](studies/kant/paper/de/main.tex) |

The study tests a proposal for deriving the synthetic unity of apperception, the autonomy of the will and the heautonomy of reflective judgment from one principle of activity. The proposal requires each new demand to be met while preserving those already satisfied. A [two-state countermodel](studies/kant/lean/Alternatives.lean) separates the truth of all twenty-one propositions from the existence of a state satisfying the demands together. The [one-state construction](studies/kant/lean/Article.lean) shows how little is required for a common state if the interpretation of activity is left open.

[Study and results](studies/kant/README.md) · [Trilingual list of propositions](studies/kant/lean/Formulas.csv) · [Proof index](studies/kant/lean/ProofIndex.csv) · [Axiom dependencies](studies/kant/verification/lean-4.8.0.txt)

## Verification

Use Lean 4.8.0 with Lake, Python 3.9 or later, Make and a POSIX shell. The checks run offline with the toolchain installed.

~~~sh
make check
~~~

Use `make kant` for the trilingual article and its 217 declarations, `make corpus` for the 17 base modules and the recoverability paper, and `make catalog` for the reading index. Run `make database` to regenerate the index and create a local SQLite database. The builds for the two studies remain independent.

## Statement on the use of AI / AI 使用聲明

I proposed the idea for this project and used OpenAI’s 6.3 Astra to carry out the formalization. I also used Astra to review the resulting work. I don’t think my own ability to spot mistakes in this work exceeds the model’s. Based on the checks so far, I think the work is ready to share. If you’re interested, I welcome you to check the proofs, challenge the interpretations, or suggest improvements.

這個專案的構想由我提出。我用 OpenAI 的 6.3 Astra 模型完成形式化，也用 Astra 審核了做出來的成果。我不認為自己辨識這些錯誤的能力比這個模型強。就目前的檢查結果來看，我認為這份工作可以發表。歡迎有興趣的讀者驗證證明、檢視對原典的解讀，或提出改進建議。

The manuscripts are unsigned working papers. Lean checks what follows from the stated premises; the choice of premises and the readings of the source texts remain open to review.
