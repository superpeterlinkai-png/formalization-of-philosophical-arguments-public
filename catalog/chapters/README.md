# Adding a chapter

Keep the existing C and Q identifiers stable. A new chapter may cite an existing proof or introduce new Lean files. Record the work, edition, textual locus, interpretation and inferential assumptions in the study. If the chapter adds proofs, include their build and axiom audit in the root verification target. Check the source passages independently of Lean.

Add one UTF-8 JSONL file here for the chapter. Each line holds one object with the following fields.

| Field | Meaning |
| --- | --- |
| id | A unique, permanent chapter code and number such as ABC-001 |
| work | Author and original title |
| locator | Edition with chapter, section, line or page |
| title | Short statement of the reconstructed claim |
| formula | The proposition in the notation used in the chapter |
| proofs | A nonempty array of objects with name, source, line and premises |

Each proof object records a qualified theorem name, repository-relative Lean source path, one-based declaration line and the premises in a string. The builder checks uniqueness, file paths and declaration lines. Rerun `make database`, inspect the change to the index and run `make check`. Include the study, its formal sources, the JSONL and the updated Markdown index in the same commit.

Chapter entries expand the argument and proof tables. The 17-module base inventory is a reproducible edition. A revised edition of that inventory must update the dependency, theorem and audit files together with their verification expectations. Editing a chapter index alone does not extend the set of verified base theorems.

The [seven author chapters](../../corpus/chapters/README.md) also record `source_words`, `source_url`, `kind` and `symbols` for each passage. Their formulae follow the typed notation checked by `corpus/chapters/check.py`. The optional `uses` array lists earlier case IDs called directly by the principal proof. Keep the [edition register](../SOURCES.md) in sync when adding a source.
