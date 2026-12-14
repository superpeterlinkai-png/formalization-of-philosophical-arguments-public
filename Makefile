.PHONY: check kant corpus catalog database
check: kant corpus catalog

kant:
	$(MAKE) -C studies/kant check

corpus:
	$(MAKE) -C corpus verify

catalog:
	python3 catalog/build.py

database:
	python3 catalog/build.py --write
