#!/bin/sh
# Inventory for the proof library. The standalone Challenge is checked
# separately by scripts/check_sources.py.
cd "$(dirname "$0")/.." || exit 1
grep -rn --include='*.lean' -w 'sorry' \
  Anderson4D Anderson4D.lean Solution Solution.lean Verify.lean scripts |
  awk '{print} END {print "---"; print "sorry count: " NR}'
