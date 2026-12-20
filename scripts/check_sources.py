#!/usr/bin/env python3
"""Check Lean sources and umbrella coverage, including in a source archive."""

import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "Anderson4D"
CHALLENGE = ROOT / "Challenge.lean"
SIGNATURE = re.compile(
    r"^theorem theorem11 : ∀ \(M : NoiseModel\) \(ρ : SmoothCutoff\), Palomar\.MainLawStatement M ρ := by"
    r"\s+(?P<hole>sorry)\s+end\s+end Anderson4D\s*\Z", re.MULTILINE
)
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by|extern)\b")
IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)\s*$", re.MULTILINE)
TOKENS = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')


def strip_comments(text):
    """Mask string literals and nested Lean comments while retaining line numbers."""
    result = []
    pos = 0
    while match := TOKENS.search(text, pos):
        result.append(text[pos:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            for delimiter in re.finditer(r"/-|-/", text[end:]):
                depth += 1 if delimiter[0] == "/-" else -1
                if not depth:
                    end += delimiter.end()
                    break
            else:
                sys.exit("Unterminated block comment")
        result.append(" " + "\n" * text.count("\n", match.start(), end))
        pos = end
    return "".join(result) + text[pos:]


def release_sources():
    """Include unused sources too. Skip local build outputs and work directories."""
    for directory, dirs, files in os.walk(ROOT):
        base = Path(directory)
        if base == ROOT:
            dirs[:] = sorted(set(dirs) - {".git", ".lake", "lakebuild", "ASTRA", "tmp"})
        for name in sorted(files):
            if name.endswith(".lean"):
                yield base / name


def check():
    if not CHALLENGE.is_file():
        sys.exit("Missing root Challenge.lean")
    if (LIB / "Prop36/WIP").exists():
        sys.exit("Remove Prop36/WIP before release")
    files = list(release_sources())
    sources = [p for p in files if LIB in p.parents]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources}
    umbrella = ROOT / "Anderson4D.lean"
    imports = IMPORT.findall(strip_comments(umbrella.read_text()))
    if set(imports) != modules or len(imports) != len(modules):
        sys.exit(f"Umbrella mismatch or duplicate imports: {set(imports) ^ modules}")

    for path in files:
        if path.is_symlink():
            sys.exit(f"Lean symlink: {path}")
        text = path.read_text()
        size = len(text.splitlines())
        if size > 10000:
            sys.exit(f"{path} has {size} lines")
        lean = strip_comments(text)
        if path == CHALLENGE:
            if size > 1000 or len(text.encode()) > 102400:
                sys.exit("Challenge exceeds Palomar size limit")
            if IMPORT.findall(lean) != ["Mathlib"]:
                sys.exit("Challenge should import only Mathlib")
            theorem = SIGNATURE.search(lean)
            if not theorem:
                sys.exit("Expected the Palomar placeholder only in the final Challenge theorem")
            # Scan every definition and the statement itself before the placeholder.
            lean = lean[:theorem.start("hole")]
            print(f"Challenge: {size} lines, {len(text.encode())} bytes, one open theorem")
        elif re.search(r"\bimport\s+(?:all\s+)?Challenge\b", lean):
            sys.exit(f"{path}: proof sources may not import Challenge")
        if match := FORBIDDEN.search(lean):
            line = lean.count("\n", 0, match.start()) + 1
            sys.exit(f"{path}:{line}: forbidden token {match[0]}")
        if not re.match(r"\s*module\b", lean):
            sys.exit(f"{path.relative_to(ROOT)}: missing module header")

    cfg = json.loads((ROOT / "comparator.json").read_text())
    if cfg != dict(challenge_module="Challenge", solution_module="Solution",
                   theorem_names=["Anderson4D.theorem11"], definition_names=[],
                   permitted_axioms=["propext", "Quot.sound", "Classical.choice"]):
        sys.exit("Unexpected comparison target or trust policy")
    print(f"{len(files)} modules checked, {len(modules)} umbrella imports")


if __name__ == "__main__":
    check()
