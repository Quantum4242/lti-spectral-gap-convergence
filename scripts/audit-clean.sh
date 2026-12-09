#!/usr/bin/env bash
# Reproduce the strict clean project audit. Requires Elan, Lake, Python 3.
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake update
lake exe cache get
# Never remove downloaded Mathlib dependencies; rebuild only this project's modules.
rm -f .lake/build/lib/lean/LTI.olean
rm -rf .lake/build/lib/lean/LTI
mkdir -p .lake/build/lib/lean/LTI
: > lean-audit.log
status=0
while IFS= read -r f; do
  lake env lean -o ".lake/build/lib/lean/${f%.lean}.olean" "$f" 2>&1 | tee -a lean-audit.log || status=1
done < scripts/audit-order.txt
test "$status" -eq 0
python3 - <<'PY'
import re
from pathlib import Path
s = Path('lean-audit.log').read_text()
assert not re.search(r'sorryAx|declaration uses .sorry.|error:', s)
expected = set()
for p in [Path('LTI.lean'), *Path('LTI').glob('*.lean')]:
    expected.update(re.findall(r'^#print axioms (LTI\.\S+)', p.read_text(), re.M))
reports = re.findall(r"^'(LTI\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", s, re.M)
assert len(expected) == len(reports) == 893
assert {name for name, _ in reports} == expected
for name, axioms in reports:
    assert set(axioms.replace(',', ' ').split()) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
print('PASS: all 893 declared axiom audits, including the main theorem')
PY
