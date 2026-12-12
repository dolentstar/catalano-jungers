"""Require a complete axiom report for every result in Audit.lean."""

import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = set(
    re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.MULTILINE)
)
results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", sys.stdin.read())
if not expected or {name for name, _ in results} != expected:
    sys.exit("Incomplete Lean axiom report")
for name, dependencies in results:
    extra = {item.strip() for item in dependencies.split(",")} - allowed
    if extra:
        sys.exit(f"Unexpected axioms in {name}: {extra}")
print(f"Axiom audit passed for {len(expected)} declarations.")
