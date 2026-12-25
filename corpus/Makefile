PYTHON ?= python3
XELATEX ?= xelatex
LATEX_FLAGS = -no-shell-escape -interaction=nonstopmode -halt-on-error
PAPERS = Recoverability Philosophical_Arguments_56

.PHONY: all verify index pdf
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
	$(PYTHON) chapters/check.py
	$(PYTHON) ethics/index.py

pdf:
	@set -eu; cd paper; for name in $(PAPERS); do \
		for run in 1 2 3; do \
			$(XELATEX) $(LATEX_FLAGS) "$$name.tex"; \
		done; \
	done
