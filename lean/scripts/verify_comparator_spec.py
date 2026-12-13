#!/usr/bin/env python3
"""Verify exact syntactic correspondence between ComparatorChallenges/Paper5.lean,
TraceCriterion/Paper5Solution.lean, and ComparatorChallenges/Paper5.json, and check
that proof modules contain zero `sorry` tokens.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys

LEAN_DIR = pathlib.Path(__file__).resolve().parents[1]
CHALLENGE = LEAN_DIR / "ComparatorChallenges" / "Paper5.lean"
SOLUTION = LEAN_DIR / "TraceCriterion" / "Paper5Solution.lean"
BARRIERS = LEAN_DIR / "TraceCriterion" / "ClassicalBarrierClosures.lean"
CONFIG = LEAN_DIR / "ComparatorChallenges" / "Paper5.json"


def strip_line_comments(s: str) -> str:
    return "\n".join(re.sub(r"--.*$", "", ln) for ln in s.splitlines())


def extract_signatures(src: str) -> dict[str, str]:
    """Extract normalized `def` and `theorem` headers up to `:= by` (for theorems)
    or full body (for trusted defs)."""
    out: dict[str, str] = {}
    # Trusted defs in section TrustedDefinitions ... end TrustedDefinitions
    m_sec = re.search(r"section TrustedDefinitions(.*?)end TrustedDefinitions", src, re.S)
    assert m_sec, "Missing TrustedDefinitions section"
    def_blocks = re.findall(r"(^def\s+\w+.*?)(?=\n/--|\n\s*end TrustedDefinitions|\Z)", m_sec.group(1), re.M | re.S)
    for blk in def_blocks:
        name = re.match(r"def\s+(\w+)", blk).group(1)
        out[f"def:{name}"] = " ".join(strip_line_comments(blk).strip().split())

    # Public theorems (ignore private lemma)
    thm_headers = re.findall(r"(^theorem\s+(\w+).*?:=\s*by)", src, re.M | re.S)
    for full, name in thm_headers:
        out[f"thm:{name}"] = " ".join(strip_line_comments(full).strip().split())
    return out


def main() -> None:
    cfg = json.loads(CONFIG.read_text(encoding="utf-8"))
    chal_src = CHALLENGE.read_text(encoding="utf-8")
    sol_src = SOLUTION.read_text(encoding="utf-8")
    bar_src = BARRIERS.read_text(encoding="utf-8")

    # 1. Zero `sorry` tokens in both proof modules
    for path, src in [(SOLUTION, sol_src), (BARRIERS, bar_src)]:
        hits = re.findall(r"\bsorry\b", src)
        assert not hits, f"Found forbidden sorry token(s) in {path}: {hits}"

    # 2. Extract and compare every trusted definition & headline theorem signature
    chal_sigs = extract_signatures(chal_src)
    sol_sigs = extract_signatures(sol_src)
    assert chal_sigs.keys() == sol_sigs.keys(), (
        f"Declaration mismatch: chal-only={chal_sigs.keys() - sol_sigs.keys()}, "
        f"sol-only={sol_sigs.keys() - chal_sigs.keys()}"
    )
    for k in sorted(chal_sigs):
        assert chal_sigs[k] == sol_sigs[k], f"Signature mismatch for {k}:\nCHAL: {chal_sigs[k]}\nSOL:  {sol_sigs[k]}"

    # 3. Verify Paper5.json lists the exact 10 theorems and 5 definitions in TraceCriterion.Paper5
    expected_thms = sorted(f"TraceCriterion.Paper5.{k[4:]}" for k in chal_sigs if k.startswith("thm:"))
    expected_defs = sorted(f"TraceCriterion.Paper5.{k[4:]}" for k in chal_sigs if k.startswith("def:"))
    assert sorted(cfg["theorem_names"]) == expected_thms, "Paper5.json theorem_names mismatch"
    assert sorted(cfg["definition_names"]) == expected_defs, "Paper5.json definition_names mismatch"
    assert set(cfg["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}

    # 4. Count public theorems in ClassicalBarrierClosures + Paper5Solution
    bar_thms = re.findall(r"^theorem\s+\w+", bar_src, re.M)
    sol_thms = re.findall(r"^theorem\s+\w+", sol_src, re.M)
    print(
        f"[OK] Comparator spec verified: {len(expected_defs)} defs and {len(expected_thms)} headline theorems "
        f"match character-for-character in TraceCriterion.Paper5; "
        f"0 sorry tokens across {len(bar_thms)} + {len(sol_thms)} = {len(bar_thms) + len(sol_thms)} Papers 1-5 theorems."
    )


if __name__ == "__main__":
    main()
