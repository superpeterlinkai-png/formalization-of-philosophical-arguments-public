PYTHON ?= python3
XELATEX ?= xelatex
LATEX_FLAGS = -no-shell-escape -interaction=nonstopmode -halt-on-error
PAPERS = Recoverability Philosophical_Arguments_56

.PHONY: all verify index pdf epub
all: verify pdf

index:
	$(PYTHON) tools/find_theorem.py --validate

verify: index
	$(PYTHON) tools/check_corpus.py --in-place
	$(PYTHON) tools/check_research.py
	$(PYTHON) -B tools/check_signatures.py
	$(PYTHON) -B tools/logic_check.py
	$(PYTHON) -B tools/semantic_review.py
	$(PYTHON) -B tools/check_passages.py
	$(PYTHON) -B tools/reading_index.py
	$(PYTHON) -B tools/replay.py
	$(PYTHON) -B tools/commentary.py
	$(PYTHON) -B tools/check_notes.py
	$(PYTHON) -B tools/terms.py
	$(PYTHON) -B tools/variants.py
	$(PYTHON) -B tools/system_readings.py
	$(PYTHON) -B tools/review_rounds.py
	$(PYTHON) -B tools/reader_review.py
	$(PYTHON) -B tools/numbered_review.py
	$(PYTHON) -B tools/repeated_review.py
	$(PYTHON) -B tools/retained_review.py
	$(PYTHON) -B tools/companion_review.py
	$(PYTHON) -B tools/followup_review.py
	$(PYTHON) -B tools/revisions.py
	$(PYTHON) -B tools/source_pairs.py
	$(PYTHON) -B tools/synthesis.py
	$(PYTHON) chapters/check.py
	$(PYTHON) -B tools/audit_counts.py
	$(PYTHON) ethics/index.py
	$(PYTHON) -B tools/check_links.py

.PHONY: synthesis
synthesis:
	$(PYTHON) -B tools/synthesis.py

epub:
	$(PYTHON) -B tools/epub.py systems/Reader.epub

pdf:
	@set -eu; cd paper; for name in $(PAPERS); do \
		for run in 1 2 3; do \
			$(XELATEX) $(LATEX_FLAGS) "$$name.tex"; \
		done; \
	done
