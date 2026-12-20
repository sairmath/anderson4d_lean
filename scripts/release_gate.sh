#!/usr/bin/env bash
# Local proof and documentation checks. Registry verification is separate.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 scripts/check_sources.py "$@"
python3 scripts/paper_index.py --check
python3 scripts/check_doc_links.py
lake build
python3 scripts/check_blueprint.py

# Check the names as well as the reported axiom sets. Lean can wrap the list.
lake env lean Verify.lean | python3 -c '
from pathlib import Path
import re
import sys

out = sys.stdin.read()
print(out)
expected = set(re.findall(r"^#print axioms (\S+)", Path("Verify.lean").read_text(), re.M))
reported = {}
for name, axioms in re.findall(r"\x27([^\x27]+)\x27 depends on axioms:\s*\[([^\]]*)\]", out):
    reported[name] = {a.strip() for a in axioms.split(",")}
for name in re.findall(r"\x27([^\x27]+)\x27 does not depend on any axioms", out):
    reported[name] = set()
required = {"Anderson4D.main_law", "Anderson4D.theorem11", "Anderson4D.registered_statement_eq"}
if required - expected:
    sys.exit(f"Missing required audits in Verify.lean: {required - expected}")
if reported.keys() != expected:
    sys.exit(f"Missing or unexpected audit reports: {expected ^ reported.keys()}")
for name, axioms in reported.items():
    if extra := axioms - {"propext", "Quot.sound", "Classical.choice"}:
        sys.exit(f"Unexpected axioms in {name}: {extra}")
print(f"Checked {len(reported)} axiom reports")
'
lake env lean --run scripts/CheckSolution.lean
echo "Local proof and documentation checks passed."
