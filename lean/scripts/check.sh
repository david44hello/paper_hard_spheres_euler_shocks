#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if [[ ${1-} == --test ]]; then
  test -s RegistryChallenge.lean
  test -s RegistrySolution.lean
  test -s comparator.json
  test -s PrintAxioms.lean
  exit 0
fi

lake build RegistrySolution
report_file=$(mktemp)
trap 'rm -f "$report_file"' EXIT
lake env lean PrintAxioms.lean > "$report_file"
cat "$report_file"
python3 - "$report_file" <<'PY'
import json
import re
import sys
from pathlib import Path


def check(report_path):
    report = Path(report_path).read_text()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    targets = json.loads(Path("comparator.json").read_text())["theorem_names"]
    findings = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report))
    missing = [t for t in targets if t not in findings]
    if missing:
        raise SystemExit(f"Incomplete axiom report, missing: {missing}")
    for name, result in findings.items():
        extra = {axiom.strip() for axiom in result.split(",") if axiom.strip()} - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms in {name}: {sorted(extra)}")
    print(f"AXIOMS OK: {len(findings)} declarations checked, all <= {{propext, Classical.choice, Quot.sound}}")


if __name__ == "__main__":
    check(sys.argv[1])
PY

lake --no-cache comparator --config=comparator.json
