# Adding a chapter

[Chinese philosophy · 中國哲學](../CHINESE.md) · [Editions](../SOURCES.md) · [Notation and verification](../../corpus/chapters/README.md)

The Chinese records use `DDJ-001` to `DDJ-101`, `LYU-001` to `LYU-076` and `SMR-001` to `SMR-056`. DDJ-001 to DDJ-081 follow the chapter numbers. DDJ-082 to DDJ-101 use the explicit chapter field. For the other two series, use `locator` to recover the passage.

Keep the existing C and Q identifiers stable. A new chapter may cite an existing proof or introduce new Lean files. Record the work, edition, textual locus, interpretation and inferential assumptions in the study. If the chapter adds proofs, include their build and axiom audit in the root verification target. Check the source passages independently of Lean.

Add one UTF-8 JSONL file here for the chapter. Each line holds one object with the following fields.

| Field | Meaning |
| --- | --- |
| id | A unique, permanent chapter code and number such as ABC-001 |
| work | Author and original title |
| locator | Edition with chapter, section, line or page |
| title | Short statement of the reconstructed claim |
| source_reading | What the passage says and how it contributes to the surrounding argument |
| back_translation | A reading of the formula with each condition, scope and conclusion made explicit |
| scope_note | What the formalization supplies, restricts or leaves open |
| source_url | Link to the cited edition or passage |
| source_words | A short quotation or search key locating the passage |
| symbols | Local meanings of the variables and predicates |
| kind | The task performed by the formalization, such as a conditional inference or a countermodel |
| uses | IDs of other principal proofs directly invoked in the proof term, empty when there are none |
| formula | The proposition in the notation used in the chapter |
| proofs | A nonempty array of objects with name, source, line and premises |

Each proof object records a qualified theorem name, repository-relative Lean source path, one-based declaration line and the premises in a string. The builder checks uniqueness, file paths and declaration lines. Rerun `make database`, inspect the change to the index and run `make check`. Include the study, its formal sources, the JSONL and the updated Markdown index in the same commit.

Chapter entries expand the argument and proof tables. The 17-module base inventory is a reproducible edition. A revised edition of that inventory must update the dependency, theorem and audit files together with their verification expectations. Editing a chapter index alone does not extend the set of verified base theorems.

The [ten chapters](../../corpus/chapters/README.md) use the typed notation checked by `corpus/chapters/check.py`. English back-translations cover the first seven chapters. The three Chinese chapters provide their readings, back-translations and scope notes in Chinese. Keep the [edition register](../SOURCES.md) in sync when adding a source.

For a source reading, use `source_reading` to explain the particular line of thought that led to the displayed statement. Preserve what the author is trying to explain, including changes of speaker or scope. When the example asks a further question, give the reason for asking it and identify its added assumptions. A phrase used to locate a passage can be much shorter than the argument it locates.
