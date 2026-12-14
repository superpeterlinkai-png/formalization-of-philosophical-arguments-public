#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
for module in KantActivity KantTree Cuts Alternatives Origin Critiques Article
do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean Audit.lean > audit.txt
if grep -E 'sorryAx|[Ee]rror:|[Ww]arning:' audit.txt; then exit 1; fi
test "$(grep -c '^#print axioms' Audit.lean)" = "$(grep -c 'axiom' audit.txt)"
test "$(grep -c '^#print axioms' Audit.lean)" = "217"
printf 'Checked theorems: '
grep -c 'axiom' audit.txt
