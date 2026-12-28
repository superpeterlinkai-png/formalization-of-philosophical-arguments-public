# Formalization database

[项目首页](../README.md) · [全库目录](GUIDE.md) · [作者与著作](../corpus/systems/README.md)

[Back-translations and semantic review](../corpus/SEMANTICS.md) · [Four tests of scope](../corpus/TranslationTests.lean)

[Browse the argument index](INDEX.md) · [Case concordance](../corpus/paper/cases.csv) · [Kant concordance](../studies/kant/lean/ProofIndex.csv) · [Adding a chapter](chapters/README.md)

The database has two levels. A theorem has a name, statement, location and Lean dependencies. An argument is a reading of a passage or a proposition in a research article. One argument may require several proofs. Several arguments may cite different parts of one theorem. Neither the number of theorems nor the number of readings measures how many independent arguments an author made.

## Read in context

The `alignment` table holds a back-translation of each displayed proposition and a note on its scope. Read it alongside the source account. For Q07 the two historical arguments have separate labels within one source entry.

~~~sql
SELECT a.id, s.explanation, a.formula, b.back_translation, b.scope_note, p.name
FROM argument a JOIN source_reading s ON a.id = s.argument_id
JOIN alignment b ON a.id = b.argument_id JOIN proof p ON a.id = p.argument_id
WHERE a.id IN ('C01', 'C24', 'Q07');
~~~

[Passages and proof limits](../corpus/READINGS.md) places the mathematical tests alongside the author’s argument. In a local database, query `SELECT argument_id, explanation FROM source_reading WHERE argument_id = 'C24'` for the corresponding reading.

## Compare texts and proofs

[Chinese philosophy · 中國哲學](CHINESE.md) · [道德經](texts/Daodejing.md) · [論語](texts/Analects.md) · [宋明理學](texts/SongMing.md)

[Spinoza](texts/Spinoza.md) · [Descartes](texts/Descartes.md) · [Marx](texts/Marx.md) · [Aristotle](texts/Aristotle.md) · [Ethica I–V](ETHICA.md)

[Original 56 selections](texts/Corpus.md) · [Leibniz](texts/Leibniz.md) · [Hume](texts/Hume.md) · [Husserl](texts/Husserl.md) · [Editions](SOURCES.md)

The main corpus contains 635 selections, including the 56 original cases. Its ten chapters contribute 579 statements and 583 named proofs. The separate Kant study has 21 targets. The `source_reading` and `alignment` tables cover all 656 records. The `passage` table supplies the textual fragment and symbol key for each of the 579 chapter entries. The `ethica` table includes the Latin statement, its page, the formal reconstruction and any additional note.

~~~sql
SELECT a.id,a.work,a.locator,s.fragment,s.symbols,a.formula,p.name,p.source,p.line
FROM argument a JOIN passage s ON s.argument_id=a.id
JOIN proof p ON p.argument_id=a.id
WHERE a.id IN ('LBN-016','HUM-003','HUS-006');
~~~

## Chinese philosophy

The three Chinese chapters add 233 reconstructions. The *Daodejing* has 101 entries across 81 chapters, including 12 on Wang Bi’s glosses. The *Analects* has 76 entries on 75 passages across all 20 books, with full coverage of the first two books. The remaining 56 entries treat Zhou Dunyi, Zhang Zai, Zhu Xi and Wang Shouren. The new entries give Chinese readings and back-translations.

To follow the argument about rectifying names, start with the five successive conditions in [LYU-025](texts/Analects.md#lyu-025). [LYU-026](texts/Analects.md#lyu-026) uses that proof to recover a necessary condition and supplies a countermodel to the converse.

~~~sql
SELECT a.id, a.locator, t.fragment, s.explanation, a.formula,
       b.back_translation, b.scope_note, p.name, p.source, p.line
FROM argument a
JOIN passage t ON t.argument_id = a.id
JOIN source_reading s ON s.argument_id = a.id
JOIN alignment b ON b.argument_id = a.id
JOIN proof p ON p.argument_id = a.id
WHERE a.id IN ('LYU-025', 'LYU-026')
ORDER BY a.id;

SELECT result, premise FROM chapter_use WHERE result = 'LYU-026';
~~~

## Edition notes

The [argument map](STRUCTURE.md) separates philosophical affinities from Lean dependencies. The [notation supplement](annotations.json) clarifies grouping, types and implicit arguments in 29 of the 4,391 base formulae. In a subscript written as `prior[x:=x,y:=y]`, the two assignments supply named implicit parameters. The local database applies this supplement, including the type of the second projection occurrence in C37. The [revision record](../corpus/REVISIONS.md) identifies formulas changed since the original reading exercises. Consult the revised papers for the new readings. For C26–C29 the catalogue labels the modern neighbourhood models explicitly. C50 distinguishes the relevant pages of the author's first proofs.

## Data and scope

The source of the theorem inventory is [theorems.jsonl](../corpus/data/theorems.jsonl) together with [proofs.csv](../corpus/proofs.csv). Each record preserves the full Lean signature, the formula, the structural English rendering and the source readings. The JSONL also retains transcription anchors. The edited references take precedence in the 56 selected cases. An auxiliary lemma may share a reading with other lemmas. Check the cited edition before quoting a passage.

The [independent paper](../corpus/paper/Recoverability.pdf) has its own [37 declarations](../corpus/research.csv). The [Kant study](../studies/kant/README.md) has its own [261-declaration audit](../studies/kant/verification/lean-4.8.0.txt). They remain separate from the 4,391 base theorems. The study's references to the same Kantian texts serve a distinct reconstruction. C numbers identify the edited studies of passages, Q numbers the targets in the systematic argument.

## Readings and review records

[Numbered readings](../corpus/notes/README.md) · [Essays by author](../corpus/systems/README.md) · [The 4,737 judgments](../corpus/NUMBERED_REVIEW.md) · [Scope and limitations](../corpus/SEMANTICS.md)

The following queries compare the reviewed translation of a numbered claim with its present wording, return a passage in its essay, and trace the premises of Frege’s final formula. Keep the leading zeros in numbered IDs.

~~~sql
SELECT t.number, t.verdict, t.shown_back, t.reason, p.claim,
       p.scope_note, p.formula, p.locator, p.address
FROM review_trial t JOIN parallel_reading p ON p.id = t.entry
WHERE t.series = 'numbered' AND p.id IN ('0361', '2540', '4071');

SELECT p.section, p.markdown, r.locator, r.words, r.gloss,
       r.formula, r.back_translation, r.scope_note, r.source, r.proof_line,
       s.altered_formula, s.refutation
FROM reconstruction r JOIN essay_paragraph p USING (author, line)
LEFT JOIN scope_test s USING (theorem_name)
WHERE r.theorem_name = 'Read.Wittgenstein.pupil';

SELECT u.premise, b.page, b.reading, b.url
FROM begriffsschrift_use u JOIN begriffsschrift b ON u.premise = b.number
WHERE u.result = 133 ORDER BY u.premise;

SELECT * FROM review_counts ORDER BY series, kind;

SELECT version, count(*) AS pairings,
       sum(first_verdict = 'E' AND second_verdict = 'E') AS both_equivalent,
       sum(first_verdict = second_verdict) AS same_verdict,
       sum(current_back != shown_back) AS edited_since
FROM paired_latest GROUP BY version ORDER BY version;

SELECT target, version, shown_formula, shown_back, first_reason, second_reason
FROM paired_reading WHERE target = 'Recheck.Frege.twoWays'
ORDER BY version;

SELECT l.kind, l.target, d.path, d.line, s.back_translation
FROM lean_link l JOIN lean_declaration d ON d.name = l.target
LEFT JOIN supplementary_proof s ON s.name = d.name
WHERE l.origin = 'Recheck.Magnitudes.law689' ORDER BY l.kind, l.target;

SELECT s.name, s.formula, s.back_translation, s.scope_note, s.address,
       c.id, c.work, c.locator, c.claim
FROM supplementary_proof s LEFT JOIN commentary c ON c.id = s.entry
WHERE s.entry = '2595' OR s.name = 'Recheck.KantStudy.sameBearer'
ORDER BY s.path, s.line;
~~~

| Table or view | What one row records |
| --- | --- |
| `commentary` | One numbered reading, its immediate context, back-translation, limits and source. The 4,391 base numbers and 579 chapter IDs have separate links to the theorem and argument inventories. |
| `parallel_reading` | The same numbered reading with the current symbolic formula resolved through those links. |
| `essay_paragraph` | One non-blank line from the 17 essays, including headings. Keys are author and Markdown line. |
| `essay_reference` | A direct reference to a base theorem in an essay paragraph. |
| `reconstruction` | One of 548 comparisons linking a passage and essay to a theorem in `systems/arguments`. |
| `scope_test` | One deliberate change to a formula, with a counterexample and the Lean proof of its negation. |
| `tractatus`, `tractatus_edition`, `tractatus_entry` | A numbered remark, an edition link, or a link to a numbered reading. Remark numbers are text. Use `position` for the order of the 526 remarks. |
| `begriffsschrift`, `begriffsschrift_use` | One of Frege’s 133 formulas with its printed location, or a premise used for a result in the replay. |
| `lean_declaration` | Named declarations in the main library, the ten chapters, the reading series, its controls and the supplementary notes. Source file and line are recorded separately. |
| `lean_link` | The `term` links lead from theorem statements and definitions to project definitions. The `proof` links follow elaborated declarations through helpers and stop at the next named theorem. A shared passage alone does not produce a link. |
| `variant_proof` | The [35 tests in the essays and four additional Leibniz proofs](../corpus/systems/VARIANTS.md). Join to `lean_declaration` on `name` for source locations. Both this table and `supplementary_proof` include the Lean type with implicit arguments visible in `expanded`. |
| `supplementary_proof` | One theorem from the [critical notes](../corpus/notes/COMPANION.md) with its Lean type, Chinese back-translation, scope, reading address under corpus, source location and reported axioms. The optional entry links to commentary when the source supplies a number. |
| `review_trial` | One presentation to a model session. The displayed Chinese and formula remain as originally judged. E, D and U stand for agreement, difference and uncertainty. |
| `review_counts` | Counts by series and presentation kind, with distinct targets counted separately. |

The 5,602 earlier presentations in `review_trial` comprise `cases` (112), `second` (170), `reader` (583) and `numbered` (4,737). Items recur within and across exercises. Filter on `kind = 'original'` to exclude deliberate changes. A pair of E judgments is a different measure from two identical judgments. These exercises concern the displayed formulas and their Chinese renderings. The cited passages need their own textual review.

The [source review](../corpus/review/README.md) records two independent AI readings of each revised unit before the new corrections. Join `source_review` to `source_verdict` on `unit` for individual judgments. `source_agreement` compares each layer. Filter on `entry IS NOT NULL` for the 3,122 numbered entries. Other units include commentary, selected cases and cross-references that can overlap those entries.

```sql
SELECT corpus_group, count(*) AS n, sum(source_same) AS agree_on_source,
       sum(source_both_e) AS both_rate_source_e
FROM source_agreement WHERE entry IS NOT NULL GROUP BY corpus_group;
```

The [paired exercise](../corpus/REPEATED_REVIEW.md) gives each combination of wording and formula to two separate sessions. The 7,524 pairs in `paired_review` have 15,048 judgments in `paired_verdict`. They cover two versions of each of 250 numbered entries (`before`, `after`), [the other 4,487 numbered entries](../corpus/RETAINED_REVIEW.md) in the wording used at first review (`retained`), 157 entries on Chinese philosophy (`chapter`), 548 reconstructions (`reading`), 35 altered formulas (`control`), [1,188 proofs from the critical notes](../corpus/COMPANION_REVIEW.md) (`supplement`) and [609 later readings](../corpus/FOLLOWUP_REVIEW.md) (`followup`). The view `paired_latest` selects one reviewed version for each of 6,692 statements. It excludes deliberately altered formulas and separates the wording shown to the readers from later changes. `paired_counts` separates the frequency of identical verdicts from the frequency of two equivalence verdicts. `paired_reading` preserves the wording shown at review alongside the current Chinese.

The [revision register](../corpus/REVISIONS.md) identifies proofs whose propositions have changed. The table `revision` stores earlier and current names and formulas with their source locations. In `paired_latest` the judgments apply to `shown_formula` and `shown_back`. The view `paired_unchanged` restricts those rows to the ones where both strings still match. This test of the two strings leaves the interpretation of the source open.

~~~sql
SELECT p.target, p.current_target, r.locator, r.prior_name, r.current_name
FROM paired_latest AS p JOIN revision AS r ON r.prior_target = p.target
WHERE p.shown_formula <> p.current_formula
ORDER BY r.locator, p.target;
~~~

~~~sql
SELECT version, target, shown_formula, shown_back,
       first_reason, second_reason, current_back
FROM paired_reading
WHERE version <> 'control'
  AND (first_verdict <> second_verdict OR shown_back <> current_back)
ORDER BY version, target;
~~~

## Local queries

From the repository root run `make database` with Python 3.9 or later. It regenerates [INDEX.md](INDEX.md) and builds `catalog/research.sqlite` locally. The generated binary is ignored by Git. Open it in a SQLite client, or use Python's sqlite3 module. The following queries show the two routes to autonomy and the direct Lean dependencies of the reconstruction of musical notation.

~~~sql
SELECT a.id, a.title, a.formula, p.name, p.premises, p.source, p.line
FROM argument a JOIN proof p ON a.id = p.argument_id
WHERE a.id = 'Q07';

SELECT p.name, d.callee, t.source, t.line
FROM proof p
LEFT JOIN dependency d ON d.caller = p.name
LEFT JOIN theorem t ON t.name = d.callee
WHERE p.argument_id = 'C37';
~~~

| Table | Unit and coverage |
| --- | --- |
| theorem | One base theorem, with its formal type and standard axioms |
| reading | A textual interpretation associated with a base theorem, including edition and locus |
| dependency | A directed edge from a base theorem to a named theorem it uses |
| argument | One edited case, article target or later chapter entry |
| source_reading | Interpretation of the passage in context, keyed by argument ID |
| alignment | Back-translation of the displayed proposition and a note on its scope |
| passage | Source URL, source key, symbol key and kind of reconstruction in the new chapters |
| chapter_use | One direct use of a numbered chapter proof by another |
| ethica | A definition of a proposition or foundation, with Latin anchors |
| ethica_reference | A selected citation from a demonstration, indexed under its parent number |
| proof | One path from an argument to a source declaration, including premises where specified |

An absent dependency entry has different meanings for a theorem with no outgoing edges and a proof outside the base inventory. For chapter-level dependencies consult `chapter_use`. For the selected textual citations in the Ethics consult `ethica_reference`. The full text of the articles, including counterexamples and the case for each interpretive premise, remains essential to interpreting a query result.

## Chinese readings in the database

The `parallel_reading` view joins 4,970 readings to their formulae. The [seventeen-author edition](../corpus/notes/README.md) accounts for the original 4,737 entries. The 233 [Chinese philosophy entries](CHINESE.md) link directly to the relevant chapter pages. The offline reader includes both sets.
