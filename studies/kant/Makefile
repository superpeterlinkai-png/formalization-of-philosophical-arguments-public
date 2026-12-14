.PHONY: all en de zh zh-tectonic de-tectonic check
all: en de zh
en: ENGINE = pdflatex
de zh: ENGINE = xelatex

en de zh:
	cd paper/$@ && $(ENGINE) -halt-on-error -interaction=nonstopmode main.tex && $(ENGINE) -halt-on-error -interaction=nonstopmode main.tex
	mkdir -p preprints
	cp paper/$@/main.pdf preprints/kant-unity-$@.pdf

de-tectonic zh-tectonic:
	cd paper/$(@:-tectonic=) && tectonic main.tex
	mkdir -p preprints
	cp paper/$(@:-tectonic=)/main.pdf preprints/kant-unity-$(@:-tectonic=).pdf

check:
	sh lean/check.sh
	python3 verify.py
