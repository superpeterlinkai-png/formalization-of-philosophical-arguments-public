# Formalization of Philosophical Arguments

This project studies how the interpretation of a philosophical text constrains what can be derived from it. Each study pairs a paper with a formal reconstruction in Lean. The paper argues for the choice of premises. The proofs record their consequences, and countermodels identify the inferences that require further assumptions.

[論證索引 · Argument index](catalog/INDEX.md) · [Database](catalog/README.md) · [Verification](#verification)

## Independent research articles

### Systematic Unity in Kant’s Three Critiques

*A Formal Test of a Common Principle of Activity*

| Edition | Preprint | LaTeX |
| --- | --- | --- |
| 繁體中文 | [康德三大批判中的系統統一](studies/kant/preprints/kant-unity-zh.pdf) | [原始碼](studies/kant/paper/zh/main.tex) |
| English | [Systematic Unity in Kant’s Three Critiques](studies/kant/preprints/kant-unity-en.pdf) | [Source](studies/kant/paper/en/main.tex) |
| Deutsch | [Systematische Einheit in Kants drei Kritiken](studies/kant/preprints/kant-unity-de.pdf) | [Quelltext](studies/kant/paper/de/main.tex) |

The study tests a proposal for deriving the synthetic unity of apperception, the autonomy of the will and the heautonomy of reflective judgment from one principle of activity. The proposal requires each new demand to be met while preserving those already satisfied. A [two-state countermodel](studies/kant/lean/Alternatives.lean) separates the truth of all twenty-one propositions from the existence of a state satisfying the demands together. The [one-state construction](studies/kant/lean/Article.lean) shows how little is required for a common state if the interpretation of activity is left open.

[Study and results](studies/kant/README.md) · [Trilingual list of propositions](studies/kant/lean/Formulas.csv) · [Proof index](studies/kant/lean/ProofIndex.csv) · [Axiom dependencies](studies/kant/verification/lean-4.8.0.txt)

### What a Record Leaves Open

*Recoverability and the Interpretation of Philosophical Arguments*

[English manuscript](corpus/paper/Recoverability.pdf) · [LaTeX](corpus/paper/Recoverability.tex) · [Lean proofs](corpus/Recoverability.lean) · [Proof inventory](corpus/research.csv)

Wittgenstein’s example of the gramophone record in *Tractatus* 4.0141 raises a distinction between recovering a work and recovering a particular score. This paper asks which differences an observation must preserve to settle a given judgment. Two applications concern the direction of recognition in Hegel and the acquisition of a disposition in Velleman. The accompanying Lean module contains 37 declarations.

## Formalization database

[Philosophical Arguments in Three Forms](corpus/paper/Philosophical_Arguments_56.pdf) presents 56 reconstructions from 15 works. The [reading index](catalog/INDEX.md) links these cases and the 21 propositions in the Kant study to proof locations. The two numbering systems are independent. The [source collection](corpus/README.md) includes 4,391 base theorems across 17 modules and 5,389 directed dependencies. The 56 cases select examples from that inventory.

A quick search from the project root requires only Python 3.9 or later.

~~~sh
python3 corpus/tools/find_theorem.py --case 37
python3 corpus/tools/find_theorem.py 'mutual recognition'
~~~

[Build and query the SQLite database](catalog/README.md) · [Add a chapter](catalog/chapters/README.md) · [Editorial note](corpus/EDITORIAL.md)

## Verification

Use Lean 4.8.0 with Lake, Python 3.9 or later, Make and a POSIX shell. The checks run offline with the toolchain installed.

~~~sh
make check
~~~

Use `make kant` for the trilingual article and its 217 declarations, `make corpus` for the 17 base modules and the recoverability paper, and `make catalog` for the reading index. Run `make database` to regenerate the index and create a local SQLite database. The builds for the two studies remain independent.

## 中文導讀

[康德三大批判中的系統統一](studies/kant/preprints/kant-unity-zh.pdf) 檢驗統覺的綜合統一、意志自律與反思判斷力的自身立法能否由同一個主體活動原則推出。[另一篇研究](corpus/paper/Recoverability.pdf) 從維根斯坦的唱片與樂譜之例出發，考察一份記錄能讓人復原哪些差異。

[逐章論證索引](catalog/INDEX.md) 保留兩套編號。C01 至 C56 按原典編排，Q01 至 Q21 對應康德專論的命題。每列可直接開啟證明。Q07 收錄《實踐理性批判》和《道德形上學奠基》兩條自律論證，各自所用的前提見[證明對照表](studies/kant/lean/ProofIndex.csv)。

## Statement on the use of AI / AI 使用聲明

I proposed the idea for this project and used OpenAI’s 6.3 Astra to carry out the formalization. I also used Astra to review the resulting work. I don’t think my own ability to spot mistakes in this work exceeds the model’s. Based on the checks so far, I think the work is ready to share. If you’re interested, I welcome you to check the proofs, challenge the interpretations, or suggest improvements.

這個專案的構想由我提出。我用 OpenAI 的 6.3 Astra 模型完成形式化，也用 Astra 審核了做出來的成果。我不認為自己辨識這些錯誤的能力比這個模型強。就目前的檢查結果來看，我認為這份工作可以發表。歡迎有興趣的讀者驗證證明、檢視對原典的解讀，或提出改進建議。

The manuscripts are unsigned working papers. Lean checks what follows from the stated premises; the choice of premises and the readings of the source texts remain open to review.
